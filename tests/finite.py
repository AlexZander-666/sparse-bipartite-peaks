"""A finite check of edge ownership and two semantic negative controls."""
from fractions import Fraction as F
from itertools import product, permutations

def verify(word, colors, p):
    n = len(word)
    pairs = [(i,j) for i in range(n) for j in range(i) if word[i] != word[j]]
    h = [sum(word[i]!=word[j] and colors[i]==colors[j] for j in range(i))
         for i in range(n)]
    q = [(1-p)**v for v in h]
    a = [F(0)]*(n+1)
    for bits in product([0,1],repeat=len(pairs)):
        blocked=set()
        for (i,j),bit in zip(pairs,bits):
            if bit and colors[i]==colors[j]:
                blocked.add(i)
        a[n-len(blocked)] += p**sum(bits)*(1-p)**(len(bits)-sum(bits))
    c=[F(1)]
    for u in q:
        c=[(1-u)*v + u*w for v,w in zip(c+[0],[0]+c)]
    assert a==c
    return sum(q)
p=F(1,2)
assert verify('AAB','000',p)==F(9,4)
assert verify('ABA','000',p)==2
assert verify('AB','01',p)==2
assert verify('AB','00',p)==F(3,2)
assert verify('AB','00',F(1,3))==F(5,3)
t=F(1,2)
W=(1-t)+t*(1-p)**2
ind=(1-t*p)**2
assert W==F(5,8) and ind==F(9,16) and (W-ind)**2==F(1,256)
cases=0
for w in sorted(set(permutations('AABB'))):
    for c in product(range(2),repeat=4):
        for v in (F(1,3),F(2,3)):
            verify(w,c,v)
            cases+=1
print('exact conditional laws:',cases,'plus directed checks')
