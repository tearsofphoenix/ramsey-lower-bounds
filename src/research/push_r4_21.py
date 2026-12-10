import ctypes, random, time

lib = ctypes.CDLL("./libbbmc.so")
lib.find_indep_c.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_uint8), ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_uint64, ctypes.POINTER(ctypes.c_int)]
lib.find_indep_c.restype = ctypes.c_int

def read_g6(p):
    s = open(p).read().strip()
    idx = 4 if ord(s[0])==126 else 1
    n = ((ord(s[1])-63)<<12)|((ord(s[2])-63)<<6)|(ord(s[3])-63) if ord(s[0])==126 else ord(s[0])-63
    adj = [0]*n; bit=0; val=0
    for j in range(1,n):
        for i in range(j):
            if bit==0: val=ord(s[idx])-63; idx+=1; bit=6
            bit-=1
            if (val>>bit)&1: adj[i]|=1<<j; adj[j]|=1<<i
    return n, adj

def write_g6(p, n, adj):
    out = [chr(126), chr(((n>>12)&63)+63), chr(((n>>6)&63)+63), chr((n&63)+63)]
    bit=5; cur=0
    for j in range(1,n):
        for i in range(j):
            if (adj[i]>>j)&1: cur |= 1<<bit
            if bit==0: out.append(chr(cur+63)); bit=5; cur=0
            else: bit-=1
    if bit != 5: out.append(chr(cur+63))
    open(p, "w").write("".join(out) + "\n")

def is_k4_free(n, adj):
    for u in range(n):
        m = adj[u] >> (u+1); v = u+1
        while m:
            lb = m & -m; vv = v + lb.bit_length()-1; m ^= lb
            cn = adj[u] & adj[vv]; t = cn
            while t:
                lb2 = t & -t; x = lb2.bit_length()-1; t ^= lb2
                if adj[x] & cn: return False
    return True

def max_safe_from_nbr(adj, base_n, fixed_mask, v_seed, avoid_mask=0, complete=True):
    cand = adj[v_seed] & ((1<<base_n)-1)
    S = 0
    order = []
    t = cand & ~avoid_mask
    while t: lb=t&-t; order.append(lb.bit_length()-1); t^=lb
    t = cand & avoid_mask
    while t: lb=t&-t; order.append(lb.bit_length()-1); t^=lb
    if complete:
        rest = ((1<<base_n)-1) & ~cand
        t = rest & ~avoid_mask
        while t: lb=t&-t; order.append(lb.bit_length()-1); t^=lb
        t = rest & avoid_mask
        while t: lb=t&-t; order.append(lb.bit_length()-1); t^=lb
    for x in order:
        if (fixed_mask >> x) & 1: continue
        nf = adj[x] & (fixed_mask | S)
        ok = True; tt = nf
        while tt:
            lb2 = tt & -tt; y = lb2.bit_length()-1; tt ^= lb2
            if adj[y] & nf: ok = False; break
        if ok: S |= 1 << x
    return S

n0, adj0 = read_g6("runs/lazy_ext/K4_K21_k4me.g6")
base_n = 252; base_mask = (1<<base_n)-1
adj_flat = (ctypes.c_uint8 * (base_n*base_n))()
for u in range(base_n):
    for v in range(base_n):
        if (adj0[u]>>v)&1: adj_flat[u*base_n+v] = 1
verts_buf = (ctypes.c_int * base_n)()
wit_buf = (ctypes.c_int * 32)()

def no_indep(cov_mask, need):
    if need > 18: return True
    if need <= 0: return False
    vn = 0
    for v in range(base_n):
        if not ((cov_mask>>v)&1): verts_buf[vn]=v; vn+=1
    if vn < need: return True
    return lib.find_indep_c(base_n, adj_flat, vn, verts_buf, need, 0, wit_buf) == 0

# Step 1: Pre-saturate ALL FOUR vertices 257, 263, 255, 258 in K4_K21_k4me.g6 with maximally spread neighborhoods!
# Wait: 257 and 263 are non-adj; 255 adj to 257, 258, 263; 258 adj to 255, 257, 263.
# Saturate 257, 263, 255, 258 cleanly!
su_list = [253,254,256,259,260,262,252,261]
su_mask = sum(1<<u for u in su_list)

# Try a few strong saturation configs of (257, 263, 255, 258) and then greedily add as many w_k as possible!
best_n = 265
rng = random.Random(42)

# Precompute all 252 completed S candidates!
S_pool = []
for v in range(base_n):
    m = max_safe_from_nbr(adj0, base_n, su_mask, v, complete=True)
    S_pool.append((m.bit_count(), v, m))
S_pool.sort(reverse=True)
print(f"Top S_pool sizes: {[x[0] for x in S_pool[:10]]}", flush=True)

for attempt in range(40):
    adj = list(adj0)
    # Pick spread-out seeds for 257, 263, 255, 258
    v257 = rng.randrange(base_n)
    m257 = max_safe_from_nbr(adj, base_n, adj[257], v257, complete=True)
    for x in range(base_n):
        if (m257>>x)&1: adj[257] |= 1<<x; adj[x] |= 1<<257

    # Pick best v263 minimizing overlap with m257
    best_263 = (-1, 0)
    for _ in range(30):
        v = rng.randrange(base_n)
        m = max_safe_from_nbr(adj, base_n, adj[263], v, avoid_mask=m257, complete=True)
        sc = (m | m257).bit_count()
        if sc > best_263[0]: best_263 = (sc, m)
    m263 = best_263[1]
    for x in range(base_n):
        if (m263>>x)&1: adj[263] |= 1<<x; adj[x] |= 1<<263

    # Saturate 255 and 258 avoiding overlap!
    best_255 = (-1, 0)
    for _ in range(30):
        v = rng.randrange(base_n)
        m = max_safe_from_nbr(adj, base_n, adj[255], v, avoid_mask=m257|m263, complete=True)
        if m.bit_count() > best_255[0]: best_255 = (m.bit_count(), m)
    m255 = best_255[1]
    for x in range(base_n):
        if (m255>>x)&1: adj[255] |= 1<<x; adj[x] |= 1<<255

    best_258 = (-1, 0)
    for _ in range(30):
        v = rng.randrange(base_n)
        m = max_safe_from_nbr(adj, base_n, adj[258], v, avoid_mask=m255, complete=True)
        if m.bit_count() > best_258[0]: best_258 = (m.bit_count(), m)
    m258 = best_258[1]
    for x in range(base_n):
        if (m258>>x)&1: adj[258] |= 1<<x; adj[x] |= 1<<258

    b255 = adj[255] & base_mask
    b257 = adj[257] & base_mask
    b258 = adj[258] & base_mask
    b263 = adj[263] & base_mask

    # Now iteratively attach w_1, w_2, w_3, ... all with S_U = su_list!
    # The independent sets of {255, 257, 258, 263} are: {}, {255}, {257}, {258}, {263}, {257, 263}!
    rem4_isets = [
        (0, 0),
        (1, b255), (1, b257), (1, b258), (1, b263),
        (2, b257 | b263),
    ]
    W_masks = [] # list of base masks of added vertices w_1, w_2, ...

    while True:
        # Try to find a new mW from S_pool (or avoid-seeded!) that passes ALL independent subsets of W_masks x rem4_isets!
        # Since W_masks are mutually non-adjacent, any subset of W_masks of size j + any rem4_iset of size r
        # + the NEW vertex w (size 1) has size (1 + j + r), needing (21 - 1 - j - r) = (20 - j - r) in base!
        # Skip whenever 20 - j - r > 18 (i.e. j + r < 2)!
        # Precompute all subset unions of W_masks!
        W_subs = [(0, 0)]
        for wm in W_masks:
            W_subs += [(c + 1, m | wm) for c, m in W_subs]

        # Build list of (need, mask) requirements for new mW!
        reqs = []
        for j, wm in W_subs:
            for r, rm in rem4_isets:
                need = 20 - j - r
                if need <= 18:
                    reqs.append((need, wm | rm))
        # Sort hardest first (largest need, smallest popcount)!
        reqs.sort(key=lambda x: (-x[0], x[1].bit_count()))

        found_w = None
        # Generate candidate S masks: S_pool + avoid-biased from previous W_masks
        cands = [m for _, _, m in S_pool[:120]]
        if W_masks:
            unionW = 0
            for wm in W_masks: unionW |= wm
            for v in rng.sample(range(base_n), 80):
                cands.append(max_safe_from_nbr(adj, base_n, su_mask, v, avoid_mask=unionW, complete=True))

        for mW in cands:
            ok = True
            for need, prev_m in reqs:
                if not no_indep(mW | prev_m, need):
                    ok = False
                    break
            if ok:
                found_w = mW
                break

        if found_w is None:
            break
        W_masks.append(found_w)
        cur_n = 264 + len(W_masks)
        if cur_n > best_n:
            best_n = cur_n
            # Build & verify full graph!
            full_adj = list(adj)
            for mW in W_masks:
                w = len(full_adj)
                full_adj.append(0)
                for u in su_list: full_adj[w] |= 1<<u; full_adj[u] |= 1<<w
                for v in range(base_n):
                    if (mW>>v)&1: full_adj[w] |= 1<<v; full_adj[v] |= 1<<w
            k4ok = is_k4_free(cur_n, full_adj)
            outp = f"runs/lazy_ext/R4_21_n{cur_n}.g6"
            print(f"\n*** MEGA BREAKTHROUGH!! R(4, 21) >= {cur_n+1} (n={cur_n}, +{len(W_masks)} over record!) k4_free={k4ok} (attempt={attempt}) ***", flush=True)
            assert k4ok
            write_g6(outp, cur_n, full_adj)
    if attempt % 5 == 0:
        print(f"[attempt {attempt}] reached n={264+len(W_masks)} (best_n={best_n})", flush=True)

print(f"Finished! Best R(4, 21) >= {best_n + 1} (n={best_n})")
