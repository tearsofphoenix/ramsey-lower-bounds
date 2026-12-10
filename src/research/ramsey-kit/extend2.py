# Exact one-vertex extension for (s,t)-colorings: new vertex v, x_i = edge (v,i) red.
# No red K_s through v  <=> every red K_{s-1} has some vertex outside N.
# No blue K_t through v <=> every blue K_{t-1} has some vertex inside N.
import sys, subprocess
from pysat.solvers import Cadical153

def extend(s, t, g6file):
    out = subprocess.run(['./ram2', 'dump', str(s), str(t), g6file], capture_output=True, text=True, check=True).stdout
    nred = nblue = 0
    with Cadical153() as sol:
        for line in out.splitlines():
            tag, *vs = line.split()
            vs = [int(x) + 1 for x in vs]
            if tag == 'R':
                sol.add_clause([-x for x in vs]); nred += 1
            else:
                sol.add_clause(vs); nblue += 1
        ok = sol.solve()
        model = sol.get_model() if ok else None
    return ok, model, nred, nblue

if __name__ == '__main__':
    s, t, f = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    ok, model, nr, nb = extend(s, t, f)
    print(f"extendable={ok} red_K{s-1}={nr} blue_K{t-1}={nb}")
    if ok and len(sys.argv) > 4:
        red = sorted(x - 1 for x in model if x > 0)
        open(sys.argv[4], 'w').write(' '.join(map(str, red)) + '\n')
