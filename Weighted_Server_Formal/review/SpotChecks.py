"""Independent exact checks using only the Python standard library. Run without -O."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError('Use normal Python so the assertions are active.')


def rss(c, m):
    return 25 * (m+1)**2 * F(2*(m+1), m-1)**(m-1) * (2+F(5,4)*c)


def ratios():
    rho = rss(4,3)
    t = rss(48*rho,3)
    a = 1 + 8*t
    p = rss(320*a,5)
    r = rss(8*p,21)
    upper = 185 * 22**2 * 2**20 * (2 + 10*p)
    assert (rho,t,a,p) == (44800,17203212800,137625702401,4013165482013305800)
    assert 14*48*a <= 8*p and 24*a <= p
    assert r < upper < 2**102
    print('rho, RT, CA, RP =', *(int(x) for x in (rho,t,a,p)))
    print('R / 2^102 =', float(r/2**102), 'and R <', upper, '<', 2**102)
    u = F(1)
    for ell in range(1,65):
        nxt = rss(8*ell*(2*ell+1)*u,ell+2)
        assert u <= nxt < (2**(ell+14)) * (ell+2)**4 * u
        k = ell+1
        # Square the exponential form to avoid approximate logarithms.
        assert nxt**2 <= 2**(k*k+28*k) * (k+1)**(8*k)
        u = nxt
    print('One-heavy recurrence and log bound passed up to k=65.')


def dp(X, d, weight, start=None):
    """Yield the optimum after each request. Both coordinates can move at any step."""
    states = list(product(X,repeat=2))
    legal = {x:[s for s in states if x in s] for x in X}
    cost = {(s,t):d(s[0],t[0])+weight*d(s[1],t[1]) for s in states for t in states}
    row = {s:0 for s in states} if start is None else {start:0}
    while True:
        x = yield min(row.values())
        row = {t:min(v+cost[s,t] for s,v in row.items()) for t in legal[x]}


def alternate():
    runs = 0
    for v in map(F,('11/10','3/2','2','5/2','4','17/3','10','20','21')):
        for start in [(0,0),(0,2)]:
            route = dp(range(3),lambda x,y:int(x!=y),v,start)
            assert next(route) == 0
            for n in range(1,25):
                assert route.send(n%2) == (1 if start==(0,0) else min(n,v))
                runs += 1
    print('Alternating example passed for',runs,'prefix/start/weight combinations.')


def boundary(N):
    X = (0,1,N,N+1)
    V = N*N
    route = dp(X,lambda x,y:abs(x-y),V)
    assert next(route)==0
    previous, total = None, 0
    for second in (False,True):
        heavy = (0,0,0,0,N,N,N+1,N+1) if second else (0,0,1,1,N,N,N,N)
        for i in range(N):
            p,q = (0,N+i%2) if second else (i%2,N)
            remaining = iter((p,q))
            light = tuple(q if h==p else p if h==q else next(remaining) for h in heavy)
            walkers = tuple(zip(light,heavy))
            assert all(sum(x not in w for w in walkers)==1 for x in (p,q))
            if previous is not None:
                total += sum(abs(l-u)+V*abs(h-g) for (l,h),(u,g) in zip(previous,walkers))
            previous = walkers
            for _ in range(V):
                route.send(p)
                opt = route.send(q)
    assert total <= 4*V+8*(2*N-1)*(N+1) <= 22*N*N
    assert opt >= V*(N-1)
    print(f'{N:2} {4*N*V:7} {total:9} {22*N*N:9} {opt:9} {V*(N-1):9}')


if __name__ == '__main__':
    ratios()
    alternate()
    print('Four-point construction with free starting positions')
    print(' N  length  8-walker     22N^2       OPT    V(N-1)')
    for N in range(2,21):
        boundary(N)
