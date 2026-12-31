"""Exact interval and convergent product for log_2(3).

Run without -O with gmpy2 installed. See the certificate section of the paper.
A truncated division proposes a prefix. Both endpoints must then
pass the full-precision test against a separately multiplied matrix.
"""
from functools import lru_cache
import time
from gmpy2 import mpz as Z

def atan_bound(d,bits):
    """Lower grid endpoint for atanh(1/d), within two grid units."""
    at = time.perf_counter()
    # Generate sufficiently many terms. Test the tail with integers.
    n = bits*1000000//{5:4643856,7:5614709}[d]+2
    @lru_cache(maxsize=None)
    def power(k):
        return Z(d)**(2*k)
    def split(a,b):
        # p/q is the sum of d^(2*(b-i-1))/(2*i+1) for a <= i < b.
        if b-a<=18:
            p,q=0,1
            for i in range(a,b):
                u=2*i+1
                p=p*(d*d*u)+q
                q*=u
            return Z(p),Z(q)
        c=(a+b)//2
        p,q=split(a,c)
        r,s=split(c,b)
        return p*power(b-c)*s+r*q,q*s
    assert power(n)>1<<Z(bits)
    p,q=split(0,n)
    lo=((p*d)<<bits)//(q*power(n))
    print("summation d",d,"length",n,"wall",round(time.perf_counter()-at,3),flush=True)
    return lo

def bounds(bits):
    a=atan_bound(5,bits)
    b=atan_bound(7,bits)
    return 2*a+b,a+b

def multiply(x,y):
    a,b,c,d=x
    p,q,r,s=y
    return (a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s)

def transform(x,y,mat):
    a,b,c,d=mat
    u,v=x*d-b*y,a*y-c*x
    if u<0:u,v=-u,-v
    assert u>v>0
    return u,v

def guess(x,y,bits,qs,leaf=384):
    skip=max(0,x.bit_length()-2*bits-256)
    x,y=x>>skip,y>>skip
    if bits<=leaf:
        a,b,c,d=Z(1),Z(0),Z(0),Z(1)
        while c.bit_length()<=bits:
            z,r=divmod(x,y)
            x,y=y,r
            qs.append(int(z))
            a,b,c,d=a*z+b,a,c*z+d,c
        return (a,b,c,d)
    first=guess(x,y,bits//2,qs,leaf)
    u,v=transform(x,y,first)
    second=guess(u,v,bits-first[2].bit_length()+1,qs,leaf)
    return multiply(first,second)

def product(qs,start,end):
    if end-start<=32:
        a,b,c,d=1,0,0,1
        for z in qs[start:end]:
            a,b,c,d=a*z+b,a,c*z+d,c
        return Z(a),Z(b),Z(c),Z(d)
    cut=(start+end)//2
    return multiply(product(qs,start,cut),product(qs,cut,end))

def trial(digits):
    a=time.perf_counter()
    target=Z(10)**digits
    bits=target.bit_length()
    x,y=bounds(2*bits+2048)
    from array import array
    q=array('I')
    matrix=guess(x,y,bits,q)
    print("elapsed",round(time.perf_counter()-a,2),len(q),matrix[2].bit_length(),bits,"max",max(q),"position",q.index(max(q)),flush=True)
    assert min(q)>=1
    # Rebuild from the entries alone, with an independent split schedule.
    assert matrix==product(q,0,len(q))
    p,r,s,t=matrix
    assert p*t-r*s==(-1)**len(q)
    assert s>target and 0<t<s
    # Each endpoint is the same prefix followed by a tail n/d > 1.
    for A,B in ((x,y+4),(x+6,y)):
        n,d=transform(A,B,matrix)
        assert A*(s*n+t*d)==B*(p*n+r*d)
    print("completed",digits,round(time.perf_counter()-a,2),flush=True)
    for parity in [0,1]:
        big=max(q[parity::2])
        print("parity",parity,"max",big,"index",q.index(big),flush=True)
    return q


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    entries=trial(20_000_000)
    assert len(entries)==38_808_661 and max(entries)==35_381_579
