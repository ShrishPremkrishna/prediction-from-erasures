"""Check the paper: references, the claim index and the names in it, the constants, and identities on small cubes.
Python 3.10 or later, no other packages. This is not a proof. The bounds for constants use rational bounds for pi."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import asin, comb, erf, exp, pi, prod, sqrt
from pathlib import Path
import os, random, re

root = Path(__file__).resolve().parent
lean = Path(os.environ.get("LEAN_DIR", root/"lean"))
assert __debug__, "Run with assertions enabled"


def structure():
    order = re.findall(r"\\input\{(\w+)\}", (root/"paper/erasure.tex").read_text())
    src = "\n".join((root/f"paper/{x}.tex").read_text() for x in order)
    for ref, target in (("(?:eq)?ref", "label"), ("cite", "bibitem")):
        refs = {x.strip() for y in re.findall(r"\\"+ref+r"(?:\[[^\]]*\])?\{([^{}]*)\}", src) for x in y.split(",")}
        tags = re.findall(r"\\"+target+r"\{([^{}]*)\}", src)
        assert refs <= set(tags), refs-set(tags)
        assert len(tags) == len(set(tags))
        if ref == "cite":
            assert refs == set(tags), set(tags)-refs
    print("All references and citations have a target, and every source is cited.")


def names():
    """Look up the names of the claim index in the Lean files that its rows give. Rows marked 'open' have no name yet."""
    count, bad, open_ = 0, [], 0
    for line in (root/"claims.md").read_text().splitlines():
        cells = re.split(r"(?<!\\)\|", line)
        if len(cells) != 6 or cells[2].strip() in ("", "Lean") or set(cells[2].strip()) <= set("-"):
            continue
        if cells[2].strip() == "open":
            open_ += 1
            continue
        files = [lean/(x.strip()+".lean") for x in cells[3].split(",")]
        if missing := [f for f in files if not f.exists()]:
            bad.append((cells[1], "no file", [f.name for f in missing]))
            continue
        text = "\n".join(f.read_text() for f in files)
        for name in re.findall(r"`([\w.₀-₉]+)[^`]*`", cells[2]):
            if not re.search(r"(?:theorem|lemma|def|structure)\s+(?:[\w.]+\.)?"+re.escape(name.split(".")[-1])+r"(?![\w.₀-₉])", text):
                bad.append((name, [f.name for f in files]))
            count += 1
    print(count, "names of the claim index found in their files.", open_, "rows still open.")
    if bad:
        print("NOT FOUND:", *bad, sep="\n  ")
    return not bad and not open_


def constants():
    """Every numerical comparison of Sections 2 to 9. Square roots are compared after squaring where that is easy."""
    Kl, Ku, kl, ku = Q("0.63661"), Q("0.63663"), Q("0.79788"), Q("0.79789")
    assert Kl < 2/Q("3.14160") and 2/Q("3.14159") < Ku and kl**2 < 2/Q("3.14160") and 2/Q("3.14159") < ku**2
    s, s2 = Q(3, 4), Q(9, 16)
    # Section 2
    assert 1/(Kl-Q(1, 5000))**2 < Q("2.5") and Q(1, 5000) <= 2*Kl-1
    # Section 3
    a = {1: Ku}
    for j in range(1, 200, 2):
        a[j+2] = a[j]*j*j/((j+1)*(j+2))
    assert a[3]/(1-s**4) < Q(16, 100) and 3*a[3]/(1-Q(4, 2000)) < Q(4, 10)
    term = [s**(2*(j-3))*a[j]*j*j*(2+Q(5, 2)*j*j)/4 for j in (3, 5, 7, 9)]
    assert all(t < Q(c) for t, c in zip(term, ("5.85", "6.10", "4.35", "2.54")))
    assert s**4*Q(11, 9)**3 < Q(58, 100) and Q("5.85")+Q("6.10")+Q("4.35")+Q("2.54")/Q("0.42") < 25
    # Section 5
    assert Q("0.6366") <= Kl and Q("0.7978") <= kl and ku <= Q("0.798")
    assert Q(16, 9)*2 <= 4 and Q(1, 8)*Q(16, 9)+2 <= Q("2.3") and (ku+2)/kl <= 4 and 2/kl <= 3
    assert Ku**2*Q(4, 3)**3 <= 1  # K (1-x)^(-3/2) <= 1 for x <= 1/4
    assert 1/(Q(1, 4)-Q(1, 5000))**2 <= 17 and 1+15*Q("2.3")+6+34*Q("0.0142") <= 42 and Q("0.0142")**2 > Q(1, 5000)
    assert 5+50+12+1+Q("1.6") <= 70 and 72 <= Q("8.8")**2 and 4*Q("3.4")**2+4 <= Q("7.1")**2 and (Q("4.4")**4)*2 <= Q("5.3")**4
    for p, d, delta, rb, ra, rc, ta, tc in ((Q(1, 40000), Q("0.005"), Q("0.005"), "0.017", "0.57", "0.73", "0.167", "0.0005"),
                                            (Q(1, 5000), Q("0.01415"), Q(0), "0.005", "0.62", "0.78", "0.108", "0.0009")):
        rb, ra, rc, ta, tc = map(Q, (rb, ra, rc, ta, tc))
        assert p <= d*d
        assert Q("0.019")-p*(Q("0.798")+16*p+42+1750*d)-Q("24.14")*delta*d >= rb
        assert Q("0.6366")-34*p-Q("11.66")*delta >= ra and Q("0.7978")-42*p-Q("11.66")*delta >= rc
        assert 420*p+Q("31.24")*delta <= ta and 250*d*p+Q("18.02")*delta*d <= tc
        assert ta**2/(4*ra)+tc**2/(4*rc) < rb
    # Section 6
    assert Q("3.3")**2*64/7 < 100 and Q("1.3")**2 > Q("3.14160")/2
    # Section 7
    assert Q("3.14159")**4/16 > 6 and ku*(Q(1, 3)+80/(9*Q("3.14159")**2)) < 1
    assert exp(pi**2/8) < 4 and Kl*(Q(1, 24)-Q(1, 8000)-Q(1, 96)) > Q("0.019")
    # Section 8, with sigma = sqrt(7)/4
    assert Q("0.6614")**2 < Q(7, 16) < Q("0.6615")**2
    assert Q(64, 27)*10+ku/(3*Q("0.6614")**3) <= 25 and (2*Q(64, 27))**2*ku/Q("0.6614") <= 36
    assert Q(256, 81)*Q(25, 7) <= Q("3.4")**2 and Q(256, 81)*4/Q("0.6614") <= Q("4.4")**2
    # Section 9, with rho >= 3/4 and sqrt(3)/2 > .866
    r = Q("0.866")
    assert r*r < Q(3, 4) and Q("1.3") <= 4 and 7*Q(5, 3) <= 12 and Q(4, 3)/6 <= Q(1, 2)
    assert 1/r**3 <= Q("1.54") and 1/(r*(1+r)) <= Q("0.62") and (4*Q("1.54")+Q("0.62"))*ku <= Q(11, 2)
    assert ku/r**3 <= Q("1.23") and 2*Ku*Q(16, 9) <= Q("2.27") and Q(4, 3)*Q("1.23")+Q("2.27")/16 <= 2
    assert ku/3/r**3 <= Q("0.41") and Q(11, 2)+2+6*Q("0.41") <= 10
    print("The constants of all sections agree.")


def value(f, n, p):
    """V_p(f) for f given by its values on product((1, -1), repeat=n)."""
    pts, total = list(product((1, -1), repeat=n)), 0
    for k in range(n+1):
        for I in combinations(range(n), k):
            sums = {}
            for x, y in zip(pts, f):
                key = tuple(x[i] for i in I)
                sums[key] = sums.get(key, 0)+y
            total += p**k*(1-p)**(n-k)*sum(map(abs, sums.values()))/2**n
    return total


def cubes():
    G = lambda t: 2/pi*asin(t)
    for n in (1, 2, 3):  # every balanced sign function; for small p the theorem, for the others the conjecture
        for minus in combinations(range(2**n), 2**(n-1)):
            f = [-1 if i in minus else 1 for i in range(2**n)]
            for p in (Q(1, 40000), Q(1, 100), Q(1, 5), Q(49, 100)):
                assert value(f, n, p) < G(sqrt(p))
    p = Q(1, 7)
    assert value([-1, 1], 1, p) == value([-1, 1]*4, 3, p) == p and value([1]*4, 2, p) == 1  # Section 11
    assert abs(G(sqrt(.5))-.5) < 1e-12 and all(G(sqrt(k/100)) < k/100 for k in range(51, 100))
    maj = lambda w, x: 1 if sum(a*b for a, b in zip(w, x)) > 0 else -1
    five = list(product((1, -1), repeat=5))
    assert value([maj((2, 2, 1, 1, 1), x) for x in five], 5, Q(2, 5)) == Q(2689, 6250)  # Ivanisvili and Xie
    assert value([maj((1,)*5, x) for x in five], 5, Q(2, 5)) == Q(5363, 12500)


def identity():
    """(5.2) and the inequality of Lemma 2.1 for random f and g_I on four bits, and Sections 4, 6 and 9 on small cubes."""
    rnd, n, k = random.Random(1), 4, sqrt(2/pi)
    pts = list(product((1, -1), repeat=n))
    sets = [A for j in range(n+1) for A in combinations(range(n), j)]
    ch = {(A, x): prod(x[i] for i in A) for A in sets for x in pts}
    gam = {0: 0, 1: k, 2: 0, 3: -k, 4: 0}
    poly = lambda v: {A: gam[len(A)]*prod(v[i] for i in A) for A in sets}
    hat = lambda F: {A: sum(F[x]*ch[A, x] for x in pts)/2**n for A in sets}
    dot = lambda a, b: sum(a[A]*b[A] for A in sets)
    for _ in range(20):
        p = rnd.uniform(.05, .5); d = sqrt(p)
        f = {x: rnd.uniform(-1, 1) for x in pts}; m = sum(f.values())/2**n
        f = hat({x: f[x]-m for x in pts})
        g = {}
        for I in sets:
            t = {}
            g[I] = hat({x: t.setdefault(tuple(x[i] for i in I), rnd.uniform(-1, 1)) for x in pts})
        mu = {I: p**len(I)*(1-p)**(n-len(I)) for I in sets}
        q = {A: sum(mu[I]*g[I][A] for I in sets)/d**len(A) for A in sets}
        assert sum(t*t for t in q.values()) <= 1
        size = sqrt(sum(q[(i,)]**2 for i in range(n))); v = [q[(i,)]/size for i in range(n)]; lam = size/k
        H = poly(v)
        left = sum(mu[I]*dot(f, g[I]) for I in sets)
        right = lam*dot(f, poly([d*t for t in v]))-lam*dot(H, poly([d*t for t in v]))
        right += sum(mu[I]*dot(g[I], poly([v[i]*(i in I) for i in range(n)])) for I in sets)
        right += sum(d**len(A)*(f[A]-H[A])*(q[A]-lam*H[A]) for A in sets if len(A) >= 2)
        assert abs(left-right) < 1e-12
    Phi = lambda x: (1+erf(x/sqrt(2)))/2
    for _ in range(100):
        n = rnd.randint(1, 8); w = [rnd.choice((1, 1, rnd.random()**3)) for _ in range(n)]; r = sqrt(sum(t*t for t in w))
        w = [t/r for t in w]; B = sum(t**4 for t in w)
        for tau in (0, .75):
            law = {0.: 1.}
            for t in w:  # the signs x_i are absorbed in the weights
                new, e = {}, rnd.choice((1, -1))
                for y in (1, -1):
                    for z, pr in law.items():
                        c = round(z+t*(y-tau*e)/sqrt(1-tau*tau), 12); new[c] = new.get(c, 0)+pr*(1+tau*e*y)/2
                law = new
            for h in (0, .1, .5):  # (6.3)
                for z in list(law)[:40]:
                    assert sum(pr for x, pr in law.items() if abs(x-z) <= h+1e-9) <= h+sqrt((1+tau**2)/(1-tau**2)*B)+1e-9
            acc = 0
            for z in sorted(law):  # Lemma 6.3
                assert abs(1-2*acc-law[z]-1+2*Phi(z)) <= 6.6/sqrt(1-tau**2)*sqrt(B)
                acc += law[z]
            if tau == 0:  # (4.1)
                assert abs(sum(abs(x)*pr for x, pr in law.items())-k) <= B
    for _ in range(60):  # Lemmas 9.3 and 9.4, (9.2) and (4.3) with 10 and 1
        n = rnd.randint(1, 6); w = [rnd.choice((1, 1, rnd.random()**2)) for _ in range(n)]; r = sqrt(sum(t*t for t in w))
        w = [t/r for t in w]; B = sum(t**4 for t in w); z = rnd.uniform(.02, .5); pts = list(product((1, -1), repeat=n))
        gm = {1: k, 3: -k, 5: 3*k}; sg = lambda y: (y > 1e-9)-(y < -1e-9)
        poly = {A: gm[len(A)]*z**len(A)*prod(w[i] for i in A) for j in (1, 3, 5) for A in combinations(range(n), j)}
        U = {x: sum(a*b for a, b in zip(w, x)) for x in pts}
        H = {x: sum(c*prod(x[i] for i in A) for A, c in poly.items()) for x in pts}
        Psi = {x: 2*Phi(z*U[x]/sqrt(1-z*z))-1 for x in pts}
        mean = lambda F: sum(F[x] for x in pts)/2**n
        assert all(abs(H[x]-Psi[x]) <= k*z**3/3/(1-z*z)**1.5*sqrt(B)+1e-12 for x in pts)  # (8.1)
        assert mean({x: sg(U[x])*(H[x]-Psi[x]) for x in pts}) <= 2*z**3*B+1e-12
        F = {x: rnd.choice((sg(U[x]), sg(U[x]), sg(U[x]), rnd.uniform(-1, 1))) for x in pts}
        al = mean({x: (1-F[x]*sg(U[x]))*min(abs(U[x]), 1) for x in pts}); m = mean({x: abs(U[x]) for x in pts})
        main = 2/pi*asin(z)+k*z*(m-k)-k*z*al
        assert mean({x: F[x]*Psi[x] for x in pts}) <= main+5.5*z**3*B+1e-12
        assert mean({x: F[x]*H[x] for x in pts}) <= main+z**3*(10*B+al)+1e-12
        assert sqrt(B)*mean({x: abs(F[x]-sg(U[x])) for x in pts}) <= 6*B+al+1e-12
    print("The identity (5.2), examples and the estimates of Sections 1, 2, 4, 6, 8, 9 and 11 agree on small cubes.")


structure()
constants()
cubes()
identity()
if not names():
    print("The claim index is not complete: do not release.")
