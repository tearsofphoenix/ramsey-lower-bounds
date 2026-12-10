import ctypes, random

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

def safe(adj, u, v):
    if u==v or ((adj[u]>>v)&1): return False
    cn = adj[u] & adj[v]; t = cn
    while t:
        lb = t & -t; x = lb.bit_length()-1; t ^= lb
        if adj[x] & cn: return False
    return True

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

n, adj0 = read_g6("runs/lazy_ext/R4_21_n265.g6")
base_n = 252; base_mask = (1<<base_n)-1
# Add safe chord (252, 261)
assert safe(adj0, 252, 261)
adj0[252] |= 1<<261; adj0[261] |= 1<<252

# Check su2 = [264, 253, 254, 256, 259, 262, 257, 263]
su2 = [264, 253, 254, 256, 259, 262, 257, 263]
su2_mask = sum(1<<u for u in su2)
for u in su2:
    nu = adj0[u] & su2_mask
    t = nu
    while t:
        lb = t & -t; x = lb.bit_length()-1; t ^= lb
        assert (adj0[x] & nu) == 0, f"Triangle in su2: {u},{x}"
print("su2 = {264, 253,254,256,259,262, 257,263} is 100% TRIANGLE-FREE!", flush=True)

remU = [u for u in range(base_n, n) if u not in su2]
print("remU =", remU)
# Find ALL independent sets of size >= 2 in remU!
ind_sets = []
for m in range(1, 1<<len(remU)):
    S = [remU[i] for i in range(len(remU)) if (m>>i)&1]
    if len(S) < 2: continue
    if all(not ((adj0[S[a]]>>S[b])&1) for a in range(len(S)) for b in range(a+1, len(S))):
        ind_sets.append(S)
print("Indep sets of size >=2 in remU:", ind_sets, flush=True)

adj_flat = (ctypes.c_uint8 * (base_n*base_n))()
for u in range(base_n):
    for v in range(base_n):
        if (adj0[u]>>v)&1: adj_flat[u*base_n+v] = 1
verts_buf = (ctypes.c_int * base_n)()
wit_buf = (ctypes.c_int * 32)()

def no_indep(cov_mask, need):
    if need > 18: return True
    vn = 0
    for v in range(base_n):
        if not ((cov_mask>>v)&1): verts_buf[vn]=v; vn+=1
    if vn < need: return True
    return lib.find_indep_c(base_n, adj_flat, vn, verts_buf, need, 0, wit_buf) == 0

# Precompute top S2 candidates!
cS2 = sorted([(max_safe_from_nbr(adj0, base_n, su2_mask, v, complete=True).bit_count(), v, max_safe_from_nbr(adj0, base_n, su2_mask, v, complete=True)) for v in range(base_n)], reverse=True)
print("Top S2 sizes:", [x[0] for x in cS2[:10]], flush=True)

# Try saturating 252, 255, 258, 261 + picking S2!
rng = random.Random(123)
for trial in range(100):
    adj = list(adj0)
    # Saturate 252, 255, 258, 261 in random order avoiding 260's neighborhood!
    b260 = adj[260] & base_mask
    order_u = [252, 255, 258, 261]
    rng.shuffle(order_u)
    avoid = b260
    for u in order_u:
        best_m = (0, 0)
        for _ in range(25):
            v = rng.randrange(base_n)
            m = max_safe_from_nbr(adj, base_n, adj[u], v, avoid_mask=avoid, complete=True)
            sc = (m & ~avoid).bit_count() * 2 + m.bit_count()
            if sc > best_m[0]: best_m = (sc, m)
        m = best_m[1]
        for x in range(base_n):
            if (m>>x)&1: adj[u] |= 1<<x; adj[x] |= 1<<u
        avoid |= m

    # Now check ALL top 60 S2 candidates!
    # Wait: S2 must be triangle-free with su2_mask in the NEW adj! (None of 252,255,258,261 are in su2, so su2_mask edges unchanged!)
    b_map = {u: (adj[u] & base_mask) for u in remU}
    # Check each S2
    for sz, vs, mS2 in cS2[:80]:
        ok = True
        for I in ind_sets:
            need = 20 - len(I)
            cov = mS2
            for u in I: cov |= b_map[u]
            if not no_indep(cov, need):
                ok = False
                break
        if ok:
            # BOOM!! WORLD RECORD R(4, 21) >= 267 (n=266)!!
            new_adj = list(adj) + [0]
            w = 265
            for u in su2: new_adj[w] |= 1<<u; new_adj[u] |= 1<<w
            for v in range(base_n):
                if (mS2>>v)&1: new_adj[w] |= 1<<v; new_adj[v] |= 1<<w
            k4ok = is_k4_free(266, new_adj)
            print(f"\n*** MEGA BOOM!! R(4, 21) >= 267 (n=266)!! trial={trial} vs={vs}(|S2|={sz}) k4_free={k4ok} ***", flush=True)
            print("U degs (252..265):", [new_adj[i].bit_count() for i in range(252, 266)], flush=True)
            assert k4ok
            write_g6("runs/lazy_ext/R4_21_n266.g6", 266, new_adj)
            raise SystemExit(0)
    if trial % 10 == 0:
        print(f"[trial {trial}] degs 252,255,258,261 = {[adj[u].bit_count() for u in [252,255,258,261]]}", flush=True)
print("Done 100 trials.")
