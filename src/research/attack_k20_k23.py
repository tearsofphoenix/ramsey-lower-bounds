import ctypes, time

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
    S = 0; order = []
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

def attack(g6, t, base_n, su_list, uA, uB, out_g6, rem_thresh):
    n, adj = read_g6(g6)
    base_mask = (1<<base_n)-1
    adj_flat = (ctypes.c_uint8 * (base_n*base_n))()
    for u in range(base_n):
        for v in range(base_n):
            if (adj[u]>>v)&1: adj_flat[u*base_n+v] = 1
    su_mask = sum(1<<u for u in su_list)
    verts_buf = (ctypes.c_int * base_n)()
    wit_buf = (ctypes.c_int * 32)()

    cS = sorted([(max_safe_from_nbr(adj, base_n, su_mask, v, complete=True).bit_count(), v, max_safe_from_nbr(adj, base_n, su_mask, v, complete=True)) for v in range(base_n)], reverse=True)
    print(f"=== {g6} (target R(4,{t}) >= {n+2}) ===", flush=True)
    print("  Top completed S sizes:", [x[0] for x in cS[:10]], flush=True)

    best_remA = 999
    for szS, vs, mS in cS[:40]:
        goodA = []
        for va in range(base_n):
            mA = max_safe_from_nbr(adj, base_n, adj[uA], va, avoid_mask=mS, complete=True)
            covA = (adj[uA] & base_mask) | mS | mA
            remA = base_n - covA.bit_count()
            if remA < best_remA:
                best_remA = remA
                print(f"  [vs={vs}:|S|={szS}] NEW min remA={remA} (va={va}:|A|={mA.bit_count()})", flush=True)
            if remA <= rem_thresh:
                vn = 0
                for v in range(base_n):
                    if not ((covA>>v)&1): verts_buf[vn]=v; vn+=1
                res = lib.find_indep_c(base_n, adj_flat, vn, verts_buf, t - 2, 1000000, wit_buf)
                if res == 0:
                    goodA.append((va, mA, remA))
                    print(f"  *** KILLED A!! vs={vs} va={va} remA={remA} ***", flush=True)
                    if len(goodA) >= 5: break
        for va, mA, remA in goodA:
            adj2 = list(adj)
            for v in range(base_n):
                if (mA>>v)&1: adj2[uA]|=1<<v; adj2[v]|=1<<uA
            for vb in range(base_n):
                mB = max_safe_from_nbr(adj2, base_n, adj2[uB], vb, avoid_mask=mS, complete=True)
                covB = (adj2[uB] & base_mask) | mS | mB
                remB = base_n - covB.bit_count()
                if remB > rem_thresh + 5: continue
                vn = 0
                for v in range(base_n):
                    if not ((covB>>v)&1): verts_buf[vn]=v; vn+=1
                res = lib.find_indep_c(base_n, adj_flat, vn, verts_buf, t - 2, 1000000, wit_buf)
                if res == 0:
                    new_adj = list(adj2) + [0]
                    for v in range(base_n):
                        if (mB>>v)&1: new_adj[uB]|=1<<v; new_adj[v]|=1<<uB
                    w = n
                    for u in su_list: new_adj[w]|=1<<u; new_adj[u]|=1<<w
                    for v in range(base_n):
                        if (mS>>v)&1: new_adj[w]|=1<<v; new_adj[v]|=1<<w
                    k4ok = is_k4_free(n + 1, new_adj)
                    print(f"\n*** WORLD RECORD!! R(4,{t}) >= {n+2} (n={n+1})!! vs={vs} va={va}(remA={remA}) vb={vb}(remB={remB}) k4_free={k4ok} ***", flush=True)
                    assert k4ok
                    write_g6(out_g6, n + 1, new_adj)
                    return True
    print(f"  Finished. best_remA={best_remA}", flush=True)
    return False

attack("data/repos/jamesal1/graphs/K4_K20_n258.g6", 20, 252, [253,254,256,252], 255, 257, "runs/lazy_ext/R4_20_n259.g6", 145)
attack("data/repos/jamesal1/graphs/K4_K23_n319.g6", 23, 313, [316,317,318,313], 314, 315, "runs/lazy_ext/R4_23_n320.g6", 180)
