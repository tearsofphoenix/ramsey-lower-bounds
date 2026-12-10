import sys, pynauty
sys.path.insert(0, '.')
import tools

def cert(A):
    n = len(A)
    adj = {i: [j for j in range(n) if A[i][j]] for i in range(n)}
    return pynauty.certificate(pynauty.Graph(n, adjacency_dict=adj))

def comp(A):
    n = len(A)
    return [[0 if i == j else 1 - A[i][j] for j in range(n)] for i in range(n)]

def main():
    verify = '--verify' in sys.argv
    files = [a for a in sys.argv[1:] if a != '--verify']
    by_cert, pairs = {}, set()
    total = bad = 0
    for fn in files:
        for line in open(fn):
            s = line.strip()
            if not s:
                continue
            total += 1
            A = tools.g6_decode(s)
            if verify and tools.mono_k5(A):
                bad += 1
                continue
            c, cc = cert(A), cert(comp(A))
            by_cert.setdefault(c, s)
            by_cert.setdefault(cc, tools.g6_encode(comp(A)))
            pairs.add(min(c, cc))
    print(f"graphs read={total} invalid={bad} iso_classes_incl_complements={len(by_cert)} classes_up_to_complement={len(pairs)}")
    with open('classes42.g6', 'w') as f:
        for s in by_cert.values():
            f.write(s + '\n')

if __name__ == '__main__':
    main()
