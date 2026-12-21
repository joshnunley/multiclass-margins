"""Independent finite checks for Multiclass separation at every real margin.

All numbers are integers or fractions. Nothing here estimates a Gaussian
threshold, checks an asymptotic approximation or supplies a proof input.
"""
from fractions import Fraction as F
from itertools import product
from math import prod


def check(ok, message):
    if not ok:
        raise ValueError(message)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def scale(c, x):
    return tuple(c*a for a in x)


def sub(x, y):
    return add(x, scale(-1, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def square(x):
    return dot(x, x)


def contrast(x):
    return tuple(F(a)-F(sum(x), len(x)) for a in x)


def feasible(y, t):
    return all(y[0]-a >= t for a in y[1:])


def pool(z, t):
    """Water level from descending competitor scores. The true label is 0."""
    level = z[0]
    size = 1
    for x in sorted(z[1:], reverse=True):
        if x+t <= level:
            break
        level = (size*level+x+t)/(size+1)
        size += 1
    return (level, *(min(x, level-t) for x in z[1:]))


def oracle(z, t):
    """Try every face and minimize over the feasible affine projections."""
    feasible_faces = []
    for active in product((False, True), repeat=len(z)-1):
        tied = [a+t for a, keep in zip(z[1:], active) if keep]
        level = (z[0]+sum(tied))/(1+len(tied))
        y = (level, *(level-t if keep else a for a, keep in zip(z[1:], active)))
        if feasible(y, t):
            feasible_faces.append(y)
    return min(feasible_faces, key=lambda y: square(sub(y, z)))


def projections():
    tested = 0
    for k in range(2, 6):
        for raw in product([-2, 0, 1], repeat=k):
            z = contrast(raw)
            for t in [F(-3, 2), F(0), F(2, 3)]:
                y = pool(z, t)
                check(y == oracle(z, t) and sum(y) == 0, "wrong projection")
                r = sub(y, z)
                check(r[0] >= 0 and all(v <= 0 for v in r[1:]), "normal orientation")
                check(all(r[j]*(y[0]-y[j]-t) == 0 for j in range(1, k)), "slackness")
                tested += 1
    # A zero-norm ball can meet negative margins on every row, even when
    # no frame can. In rank one with X=(2,2) and opposing labels a sign
    # must lose by 2 sqrt(2) on one row.
    check(feasible((F(0), F(0)), -1) and all(
        min(2*q, -2*q) < 0 and min(2*q, -2*q)**2 * 2 > 1 for q in (-1, 1)),
        "zero-score control")
    check(not feasible(contrast((0, 2, 1)), F(-1)), "wrong sign of the margin")
    print("Projection and normal checks", tested)


def tilt():
    beta = F(1, 2)
    t = F(-1, 2)
    same_count = cross_count = saved = 0
    points = sorted(set(map(contrast, product([-1, 0, 1], repeat=3))))
    y0 = scale(t, contrast((1, 0, 0)))
    for z, w in product(points, repeat=2):
        p, q = pool(z, t), pool(w, t)
        r, s = sub(p, z), sub(q, w)
        u = add(r, scale(beta, sub(r, s)))
        same = all(pool(add(z, scale(b, sub(z, w))), t) ==
                   add(p, scale(b, sub(p, q))) for b in (beta, 2*beta))
        loss = 0 if same else beta**2*square(sub(z, w))
        same_count += int(same)
        cross_count += int(not same)
        # Minimizes ||e||²+2 e.u among feasible p+e, by completing the square.
        best = oracle(sub(p, u), t)
        for y in (best, y0, q):
            e = sub(y, p)
            change = square(e)+2*dot(e, u)
            check(change >= -loss, "wall allowance failed")
            saved += int(change < 0)
    check(min(same_count, cross_count, saved) > 0, "missing boundary control")
    print("Affine, crossing and strict reoptimization cases", same_count, cross_count, saved)


def prediction():
    """A finite filtration with initial label and three sequential tosses."""
    space = list(product((-1, 1), repeat=4))

    def mean(values):
        return F(sum(values), len(values))

    def inner(x, y):
        return mean([x[i]*y[i] for i in space])

    def predict(x, j):
        return {i: mean([x[w] for w in space if w[:j+1] == i[:j+1]]) for i in space}

    def increments(x):
        zero = {i: F(0) for i in space}
        out = []
        for j in range(4):
            next_x = predict(x, j)
            out.append({i: next_x[i]-zero[i] for i in space})
            zero = next_x
        return out

    def energy(x, prices):
        return sum(w*inner(row, row) for row, w in zip(increments(x), prices, strict=True))

    def residual_price(x, prices):
        result = prices[0]*inner(x, x)
        for j in range(3):
            old = predict(x, j)
            residual = {i: x[i]-old[i] for i in space}
            result += (prices[j+1]-prices[j])*inner(residual, residual)
        return result

    f = {i: F(int(min(i) == 1)) for i in space}
    p = inner(f, f)
    w = [F(1, 2), F(1, 2), F(3, 4), F(1)]
    inv = [1/q for q in w]
    m = [inner(predict(f, j), predict(f, j)) for j in range(4)]
    check(all(v <= p*q*q for v, q in zip(m, w)), "bad moment envelope")
    check(energy(f, inv) == residual_price(f, inv) <= 2*p, "reciprocal bound")
    star = {i: sum(row[i]/q for row, q in zip(increments(f), w)) for i in space}
    check(inner(star, f)**2 == energy(star, w)*energy(f, inv), "sharp dual")
    # Dropping the initial label prediction breaks duality at this witness.
    check(inner(star, f)**2 > energy(star, w)*(energy(f, inv)-m[0]/w[0]), "lost label")
    for j in range(4):
        x = {i: F(sum(i[j:])) for i in space}
        check(energy(x, w) == residual_price(x, w), "residual price convention")
    # The one-step constraint has zero residual allowance before seeing g_1.
    fresh = {i: F(i[1]) for i in space}
    check(inner(fresh, fresh) == 1 and set(predict(fresh, 0).values()) == {0}
          and predict(fresh, 1) == fresh, "before and after predictions conflated")
    print("Dual charge", energy(f, inv), "against cap", 2*p)


def transport():
    # Mismatches with zero score error still require projection. The
    # uncontaminated target has a fixed atom outside the truncation.
    rows = [
        (F(1, 100), (12, -6, -6), (12, -6, -6), 1, 1),
        (F(29, 100), (2, -1, -1), (1, -1, 0), 0, 0),
        (F(70, 100), (0, 0, 0), (0, 0, 0), 0, 0),
    ]
    M = F(4)
    cost = tail = err = energy = selected = 0
    for mass, target, observed, label, flag in rows:
        z, x = contrast(target), contrast(observed)
        perm = (label, 1-label, 2)
        v = tuple(x[j] for j in perm)
        y = pool(v, F(-1))
        cost += mass*(square(sub(x, z))+label)
        tail += mass*square(z)*(square(z) > M*M)
        err += mass*square(sub(y, v))
        energy += mass*flag*square(y)
        selected += mass*flag
        if label:
            check(square(sub(x, z)) == 0 < square(sub(y, v)), "label mismatch ignored")
    factor = 2+4*(M*M+1)
    check(err <= factor*cost+4*tail, "coupling estimate")
    check(energy <= 3*(1+factor)*cost+15*tail+3*M*M*selected, "small set")
    print("Label-sensitive residual energy", err, "on selected mass", selected)


def calibration():
    # A second-moment tail 1/M for M>=1 is realized by density z^(-4)
    # above one, with remaining mass at zero. Allow e to depend on eta.
    N = F(90)
    eta = 1/(9*(N*N+1))
    e = eta
    M = 8/e**2
    def factor(x):
        return 2+4*(x*x+1)
    xi = min(e**2/(2*factor(M)), 1/(9*(1+factor(N))))
    check(factor(M)*xi**2+4/M <= e**2, "initial error tolerance")
    check(3*(1+factor(N))*xi**2+15/N+3*N**2*eta <= 1, "small-set tolerance")
    # A common truncation must be >=4/e² to meet the first inequality.
    check(3*(4/e**2)**2*eta > 1, "one-cutoff counterexample")
    print("Independent cutoffs verified against a dependent tolerance")


def det(a):
    if not a:
        return F(1)
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def matrix():
    # Normal Gram G=(I+11')/2. In this basis take the self-adjoint overlap
    # R=I-e G^{-1}. Then GR=G-eI, so every matched q=1-e.
    for r in range(1, 6):
        one = [[F(int(i == j)) for j in range(r)] for i in range(r)]
        gram = [[(x+1)/2 for x in row] for row in one]
        mass = F(1, 100)
        R = [[x-2*mass*(x-F(1, r+1)) for x in row] for row in one]

        def mult(a, b):
            return [[dot(x, y) for y in zip(*b)] for x in a]

        obs = mult(gram, R)
        check(all(obs[i][j] == (1-mass if i == j else F(1, 2))
                  for i, j in product(range(r), repeat=2)), "wrong partner")
        D = [sub(x, y) for x, y in zip(one, mult(R, R))]
        check(det(gram) == F(r+1, 2**r), "basis volume")
        bound = prod(1-obs[i][i]**2 for i in range(r))
        check(0 < det(D)*det(gram) <= bound, "Hadamard bound")
        if r > 1:
            check(det(D) > bound, "missing change of basis cost undetected")
    print("Determinant checks at ranks 1 to 5, including a failed unit basis factor")


if __name__ == "__main__":
    projections()
    tilt()
    prediction()
    transport()
    calibration()
    matrix()
    print("Exact diagnostics passed.")
