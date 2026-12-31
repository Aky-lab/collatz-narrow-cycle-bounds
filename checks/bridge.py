if not __debug__: raise SystemExit("Run without -O.")
from fractions import Fraction as F
def log3(n):
 z=F(n-1,n+1)
 w=2*sum(z**i/i for i in range(1,1201,2))
 return w,w+2*z**1201/(1201*(1-z*z))
l,L=log3(2);r,R=log3(3)
a,b=r/L,R/l
def digits(x):
 k=1
 while 3**k<=x:k+=1
 return k
def count(k,g):
 d=digits(2*g);z=digits(2*k*g)
 return 4*d+2*z+4*(d+1)*(1+2*g//k)*2**d
p,q,u,v=1,0,0,1
# For k below 2^33, Barina gives m >= 2^68.
# Otherwise G <= 3k would force the following contradictions.
for j in range(33,398):
 for i in range(32,64):
  k=i*2**(j-5)
  top=(i+1)*2**(j-5)
  d,z=digits(6*top),digits(6*top**2)
  assert 4*d+2*z+4*(d+1)*7*2**d<k
n=0
while q<2**398:
 i=int(a)
 assert int(b)==i
 p,q,u,v=p*i+u,q*i+v,p,q
 a,b=1/(b-i),1/(a-i)
 assert (p*l>q*R) or p*L<q*r
 if p*l>q*R:
  g=int(1/(p*l-q*R))
  n+=1
  assert q*g<3*2**68 or count(q,g)<q,(q,g)
assert n==118
print(n,'upper convergents excluded')

from itertools import product
triples=list(product((1,2),repeat=3))
def fe(x):
 a,b,c=x
 return b-a,c-2*b+a
for d,expect in [(4,[1,2,2,2]),(8,[3,2,4,4,2,4,4,2]),(2,[3,4])]:
 for h in range(d):
  out=set()
  for x in triples:
   f,e=fe(x)
   if d==8:
    if (3*h+e)%2:continue
    for y in triples:
     if min(b-a for a,b in zip(x,y))<0:continue
     u,v=fe(y)
     if (9*h+3*e+2*v)%8==0:out.add((3*f+2*u,(9*h+3*e+2*v)//8))
   elif (3*h+e)%d==0:out.add((f,(3*h+e)//d))
  assert len(out)==expect[h],(d,h,out)
print('All 14 transition counts verified')
