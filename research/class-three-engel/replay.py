from itertools import product


one = (0, 0, 0)


def mul(left, right):
    i, j, k = left
    r, s, t = right
    shift = r + k * s
    return ((i + (-1 if j else 1) * shift) % 8, (j + s) % 2, (k + t) % 8)


G = list(product(range(8), range(2), range(8)))
inverses = {x: next(y for y in G if mul(x, y) == one) for x in G}


def power(x, n):
    value = one
    for _ in range(n):
        value = mul(value, x)
    return value


def comm(x, a):
    return mul(mul(mul(inverses[x], inverses[a]), x), a)


involutions = [x for x in G if power(x, 2) == one]
assert all(power(mul(a, b), 8) == one for a in involutions for b in involutions)
a, x = (0, 1, 0), (0, 0, 1)
word = x
orbit = []
for _ in range(4):
    word = comm(word, a)
    orbit.append(word)
assert orbit[2] != one and orbit[3] == one
print(f"Checked all {len(involutions) ** 2} ordered pairs with square one.")
print(f"Successive commutators: {orbit}.")
