"""Small independent integer checks of the incidence inequalities.

Each example spans three dimensions. This script enumerates supporting planes
through noncollinear triples. It has no role in the Lean derivation.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def cross(a,b):
    x,y,z=a
    p,q,r=b
    return (y*r-z*q, z*p-x*r, x*q-y*p)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def oriented_planes(points):
    faces={}
    for a,b,c in combinations(points,3):
        n=cross(sub(b,a),sub(c,a))
        g=gcd(*n)
        if not g:
            continue
        n=tuple(k//g for k in n)
        vals=[dot(n,sub(x,a)) for x in points]
        assert min(vals)<max(vals), 'Input must span three dimensions'
        if min(vals)<0<max(vals):
            continue
        if max(vals)>0:
            n=tuple(-k for k in n)
        bound=dot(n,a)
        assert all(dot(n,x)<=bound for x in points)
        faces[n,bound]=frozenset(x for x in points if dot(n,x)==bound)
    return list(faces.values())

def verify(name,points,expected,expected_middle):
    assert len(set(points))==len(points)<=12
    faces=oriented_planes(points)
    B=2*max(abs(y) for x in points for y in x)+2
    height=lambda x: dot(x,(1,B,B*B))
    assert len(set(map(height,points)))==len(points)
    uses=Counter()
    kinds=Counter()
    for i,F in enumerate(faces):
        # Single-point contacts do not contribute.
        edges=[F&G for j,G in enumerate(faces) if j!=i and len(F&G)>=2]
        assert 3<=len(edges)<=len(F)
        assert all(sum(p in edge for edge in edges)<=2 for p in F)
        kinds[len(edges)]+=1
        uses.update(sorted(F,key=height)[1:-1])
    assert uses.keys()<=set(sorted(points,key=height)[1:-1])
    assert max(uses.values())<=2
    N=len(faces)
    D=N-kinds[3]
    weighted=sum((k-2)*m for k,m in kinds.items())
    used=sum(uses.values())
    budget=2*(len(points)-2)
    assert N+D<=weighted<=used<=budget<=20
    assert kinds==expected and used==expected_middle,(name,kinds,used)
    print(f'{name:<28} {len(points):>2} {N:>2} {D:>2} {N+D:>4} {weighted:>4} {used:>4} {budget:>4}  {dict(sorted(kinds.items()))}')

def main():
    print('Integer coordinates. N counts facets, D counts nontriangular facets.')
    print('W sums sides minus two, I counts intermediate generators with multiplicity.')
    print('B equals twice the generator count minus four. The final column maps side count to facet count.')
    print(f'{"Example":<28}  X  N  D  N+D    W    I    B  Facets')
    cube=list(product([-2,2],repeat=3))
    verify('Tetrahedron',[(0,0,0),(1,0,0),(0,1,0),(0,0,1)],{3:4},4)
    verify('Cube',cube,{4:6},12)
    verify('Cube with extra points',cube+[(0,0,0),(0,0,2),(0,2,2),(1,1,1)],{4:6},15)
    verify('Cuboctahedron',[x for x in product([-1,0,1],repeat=3) if dot(x,x)==2],{3:8,4:6},20)
    hexagon=[(-2,0),(-1,2),(1,2),(2,0),(1,-2),(-1,-2)]
    verify('Hexagonal prism',[(x,y,z) for x,y in hexagon for z in [-1,1]],{4:6,6:2},20)
    decagon=[(3,0),(2,2),(1,3),(-1,3),(-2,2),(-3,0),(-2,-2),(-1,-3),(1,-3),(2,-2)]
    verify('Decagonal bipyramid',[(x,y,0) for x,y in decagon]+[(0,0,4),(0,0,-4)],{3:20},20)

if __name__=='__main__':
    main()

