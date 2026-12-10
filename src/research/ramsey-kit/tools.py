import sys, itertools
def g6_decode(s):
    n=ord(s[0])-63; bits=[]
    for ch in s[1:]:
        v=ord(ch)-63; bits += [(v>>k)&1 for k in range(5,-1,-1)]
    A=[[0]*n for _ in range(n)]; t=0
    for j in range(1,n):
        for i in range(j):
            A[i][j]=A[j][i]=bits[t]; t+=1
    return A
def g6_encode(A):
    n=len(A); bits=[A[i][j] for j in range(1,n) for i in range(j)]
    bits += [0]*(-len(bits)%6)
    return chr(n+63)+''.join(chr(63+int(''.join(map(str,bits[k:k+6])),2)) for k in range(0,len(bits),6))
def mono_k5(A):
    n=len(A); cnt=0
    for S in itertools.combinations(range(n),5):
        s=sum(A[a][b] for a,b in itertools.combinations(S,2))
        if s==0 or s==10: cnt+=1
    return cnt
def paley(q):
    QR={(x*x)%q for x in range(1,q)}
    return [[1 if i!=j and (i-j)%q in QR else 0 for j in range(q)] for i in range(q)]
if __name__=="__main__":
    if sys.argv[1]=="paley":
        print(g6_encode(paley(int(sys.argv[2]))))
    elif sys.argv[1]=="check":
        for line in sys.stdin:
            line=line.strip()
            if line: print(len(g6_decode(line)), mono_k5(g6_decode(line)))

def circ(n, D):
    A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j:
                d=min((i-j)%n,(j-i)%n)
                A[i][j]=int(D[d-1])
    return A
def delete(A, v):
    idx=[i for i in range(len(A)) if i!=v]
    return [[A[i][j] for j in idx] for i in idx]
