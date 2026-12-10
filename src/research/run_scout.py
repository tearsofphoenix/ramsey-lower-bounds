import subprocess, time, os

jobs = [
    # (name, s, t, seed, start_g6, init_mode)
    ("r7_8_s1",  7, 8,  101, "starts/r7_8_n218.g6",      "clone_red"),
    ("r7_8_s2",  7, 8,  102, "starts/r7_8_n218.g6",      "clone_red"),
    ("r6_7_s1",  6, 7,  201, "starts/r6_7_n114.g6",      "clone_red"),
    ("r5_9_s1",  5, 9,  301, "starts/r5_9_n132.g6",      "clone_red"),
    ("r5_11_s1", 5, 11, 401, "starts/r5_11_n182.g6",     "clone_red"),
    ("r6_9_s1",  6, 9,  501, "starts/r6_9_n182.g6",      "clone_red"),
    ("r6_9_s2",  6, 9,  502, "starts/r6_9_n182.g6",      "clone_red"),
    ("r6_10_s1", 6, 10, 601, "starts/r6_10_n203.g6",     "clone_red"),
    ("r6_10_s2", 6, 10, 602, "starts/r6_10_n203.g6",     "clone_red"),
    ("r7_9_s1",  7, 9,  701, "starts/r7_9_n251.g6",      "clone_red"),
    ("r8_9_k0",  8, 9,  801, "starts/r8_9_n328_kuz0.g6", "clone_red"),
    ("r8_9_k1",  8, 9,  802, "starts/r8_9_n328_kuz1.g6", "clone_red"),
]

TIME_SEC = 180
procs = []
for name, s, t, seed, start, init in jobs:
    logf = open(f"runs/scout/{name}.log", "w")
    cmd = [
        "./ram3", "repair", str(s), str(t), str(seed), str(TIME_SEC), start,
        "--init", init,
        "--out", f"runs/scout/{name}_SOL.g6",
        "--best", f"runs/scout/{name}_best.g6",
    ]
    p = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=logf)
    procs.append((name, p, logf))

print(f"Launched {len(procs)} parallel scout jobs for {TIME_SEC}s...", flush=True)
for name, p, logf in procs:
    rc = p.wait()
    logf.close()
    lines = open(f"runs/scout/{name}.log").read().splitlines()
    last = lines[-1] if lines else ""
    solved = os.path.exists(f"runs/scout/{name}_SOL.g6")
    print(f"{name:10s} rc={rc} SOLVED={solved} | {last}", flush=True)
