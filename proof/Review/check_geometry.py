"""Exact external check. Python 3. No imports from the Lean project."""
from itertools import product, combinations, permutations
from collections import Counter
from fractions import Fraction as F

# Each pair (a,b) denotes a+b*phi. Here phi^2=phi+1 and 2*phi=1+sqrt(5).
def add(*terms):
    return tuple(sum(cs) for cs in zip(*terms))

def neg(p):
    return -p[0], -p[1]

def mul(p,q):
    a,b=p
    c,d=q
    return a*c+b*d, a*d+b*c+b*d

def sign(p):
    a,b=p
    x,y=2*a+b,b
    if y == 0 or x*y >= 0:
        return (x+y > 0) - (x+y < 0)
    z=x if x*x > 5*y*y else y
    return (z>0)-(z<0)

def sub(p,q):
    return tuple(add(a,neg(b)) for a,b in zip(p,q))

def dot(p,q):
    return add(*(mul(a,b) for a,b in zip(p,q)))

def det(p,q,r):
    w=tuple(add(mul(q[j],r[k]),neg(mul(q[k],r[j])))
            for j,k in [(1,2),(2,0),(0,1)])
    return dot(p,w)

def need(test):
    if not test:
        raise ArithmeticError("Failed an exact check")

pts=[]
for a,b in product((1,-1), repeat=2):
    t=((0,0),(a,0),(0,b))
    pts.extend([t,t[1:]+t[:1],t[2:]+t[:2]])
need(len(set(pts)) == 12)
need(all(tuple(map(neg,p)) in pts and dot(p,p) == (2,1) for p in pts))
edges=set()
for p,q in combinations(pts,2):
    d=dot(sub(p,q),sub(p,q))
    need(sign(add(d,(-4,0)))>=0)
    if d==(4,0):
        edges.add(frozenset((p,q)))
need(len(edges)==30)
faces=[]
for p,q,r in combinations(pts,3):
    # All other points lie strictly on one side of each triangular face.
    signs={sign(det(sub(q,p),sub(r,p),sub(s,p))) for s in pts if s not in (p,q,r)}
    need(signs!={0})
    supporting=not (-1 in signs and 1 in signs)
    need(supporting == all(frozenset(e) in edges for e in combinations((p,q,r),2)))
    if supporting:
        need(0 not in signs)
        need(det(p,q,r) in {(2,2),(-2,-2)})
        faces.append((p,q,r))
need(len(faces)==20)
counts=Counter(frozenset(e) for tri in faces for e in combinations(tri,2))
need(set(counts)==edges and set(counts.values())=={2})
for p in pts:
    ring={q for q in pts if frozenset([p,q]) in edges}
    need(len(ring)==5)
    # A simple 2-regular graph on five vertices must be a single cycle.
    need(all(sum(frozenset([q,r]) in edges for r in ring)==2 for q in ring))
sixV=add(*(d if sign(d)>0 else neg(d) for d in (det(*t) for t in faces)))
need(sixV==(40,40))
# S=20 sqrt(3). Check S^3(7+3 sqrt(5))=1080 sqrt(3) V^2,
# cancelling sqrt(3) and multiplying both sides by 36.
need(mul((36*20**3*3,0),(4,6)) == mul((1080,0),mul(sixV,sixV)))
print("PASS. All 220 triples checked. 12 vertices, 30 edges of length 2, 20 equilateral facets.")
print("PASS. All vertex links are pentagons. Every edge has two incident facets.")
print("PASS. S = 20 sqrt(3), 6V = 40(1+phi), S^3/V^2 = 1080 sqrt(3)/(7+3 sqrt(5)).")

# Exact integration of the two slice polynomials justified in the review.
h=F(1,2)
v=4*(h-h**3/3+((2-h)**3-1)/9)  # in units of sqrt(3)
need(v==F(26,9))
need(27*v==78)
need(sign(add((1080,0),neg(mul((78,0),(4,6)))))>0)
print("PASS. For the unrestricted twenty-face example, V = 26 sqrt(3)/9.")
print("PASS. Its ratio 78 sqrt(3) is strictly smaller than the regular value.")

# A noncoplanar basis of three position vectors is fixed by specifying
# an ordered triangular face (equivalently a vertex-edge-face flag).
# Equal Gram matrices give a unique orthogonal transformation. Equal
# dot-product coordinate sets mean it sends all 12 vertices to vertices.
def gram(t):
    return tuple(dot(x,y) for x in t for y in t)

def signatures(t):
    return {tuple(dot(p,q) for q in t) for p in pts}

base=faces[0]
need(len(signatures(base))==12)
flags=0
for f in faces:
    for t in permutations(f):
        need(gram(base)==gram(t) and signatures(base)==signatures(t))
        flags+=1
need(flags==120)
print("PASS. Exact Gram tests give symmetries sending one flag to all 120 flags.")

# Second verification of the 20-face example. Work in (X,Y,z) with
# (x1,x2,z)=(sqrt(3)*X,Y,z). Each inequality is n dot (X,Y,z) <= 1.
# These coordinates turn every supporting plane into a rational plane.
def cross(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in [(1,2),(2,0),(0,1)])

def prod(a,b):
    return sum(x*y for x,y in zip(a,b))

def triple(a,b,c):
    return prod(a,cross(b,c))

wn=[(3,1),(0,2),(-3,1),(-3,-1),(0,-2),(3,-1)]
un=[(6,0),(3,3),(-3,3),(-6,0),(-3,-3),(3,-3)]
N=[(F(0),F(0),F(t)) for t in (-1,1)]
N.extend((F(x,2),F(y,2),F(0)) for x,y in wn)
N.extend((F(x,4),F(y,4),F(t,2)) for x,y in un for t in (-1,1))
need(len(set(N))==20 and all(x*x/3+y*y+z*z==1 for x,y,z in N))
vs=set()
for a,b,c in combinations(N,3):
    d=triple(a,b,c)
    if not d:
        continue
    p=tuple(sum(s)/d for s in zip(cross(b,c),cross(c,a),cross(a,b)))
    if all(prod(n,p)<=1 for n in N):
        vs.add(p)
need(len(vs)==30)

def facet(n):
    # Project away a coordinate with a nonzero normal component, then
    # find the cyclic order by the two monotone convex hull chains.
    k=next(i for i in range(3) if n[i])
    i,j=(k+1)%3,(k+2)%3
    points=sorted((p for p in vs if prod(n,p)==1),key=lambda p:(p[i],p[j]))
    def chain(seq):
        ans=[]
        for p in seq:
            while len(ans)>1:
                a,b=ans[-2:]
                if (b[i]-a[i])*(p[j]-a[j]) > (b[j]-a[j])*(p[i]-a[i]):
                    break
                ans.pop()
            ans.append(p)
        return ans[:-1]
    out=chain(points)+chain(reversed(points))
    need(len(out)>=3 and len(set(out))==len(out)==len(points))
    return out

fs=[facet(n) for n in N]
v6=sum(abs(triple(f[0],f[i],f[i+1])) for f in fs for i in range(1,len(f)-1))
need(v6==6*v)
print("PASS. Enumerating 1,140 plane triples gives 30 vertices and 20 facets.")
print("Facet sizes:", sorted(Counter(map(len,fs)).items()), "as (size, count).")
print("PASS. Determinant volume agrees with the slice integral.")
