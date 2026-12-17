"""Emit exactly the finite premises of the 13/8 reduction, with no data files."""
import re

# private bit, two ranks (zero for no mark), deficit, weight, offset, terminal bit
ends = {
    "F": (0, 0, 0, 0, 0, 0, 0),
    "B": (1, 0, 0, 0, -5, 0, 1),
    "C": (1, 0, 0, 1, 17, 0, 1),
    "D": (0, 0, 0, 1, 22, 0, 0),
    "P": (0, 5, 8, 2, 22, 5, 0),
    "Q": (1, 5, 8, 2, 17, 5, 1),
    "R": (0, 5, 6, 1, 6, 3, 0),
    "S": (1, 3, 3, 1, 8, 2, 1),
    "T": (0, 5, 4, 0, -10, 1, 1),
    "U": (0, 3, 1, 0, -8, 0, 1),
    "E": (1, 0, 0, 2, 36, 0, 1),
    "H": (0, 0, 0, 2, 41, 0, 0),
    "G": (1, 0, 0, 3, 54, 0, 1),
}
# Table in Sections 5 and 6. A plus sign introduces the voluntary cut.
rows = """
F 1 0/1_0F 1*1_0C
F 5 4/7_0F 5*7_0C
F 10 9*17_1B 11*17_0C <11*17_0C
F 13 12*22_1B 13*20_0C
B 1 0/1_0F 1/1_0F
B 2 1*4_1B 2*3_0C
B 5 4*8_1B 5/8_0F <6*8_0C
B 11 10*18_1B 12*18_0C <12*18_0C
B 14 13*23_1B 14*21_0C
C 1 0/1_0D 1/1_0D
C 2 1*4_1C 2*3_0E
C 4 3*7_1C 4/6_0D
C 5 4*8_1C 5/8_0D >Q
C 8 6/12_1F 8*12_0E
D 1 0/1_0D 1*1_0E
D 2 1*4_1C 2*3_0E
D 3 2/6_1F 3*5_0E
D 4 3*7_1C 4*6_0E
D 5 4/7_0D 5*8_0E >P
D 6 5*10_1C 6*9_0E
D 7 6*12_1C 7*11_0E
E 1 0/1_0H 1/1_0H
E 2 1*4_1E 2*3_0G
E 3 1/4_1D 3*4_0G
E 4 3*7_1E 4/6_0H
E 5 4*10_2C 5/8_0H
E 6 4*10_2C 6*9_0G
H 1 0/1_0H 1*1_0G
H 2 1*4_1E 2*3_0G
H 3 2/6_1D 3*5_0G
H 4 2/6_1D 4*6_0G
H 5 4/9_1D 5*8_0G
H 6 4/9_1D 6/10_0H >8*17_2C
H 7 6*12_1E 7*11_0G
H 8 6*14_2C 8/13_0H
G 1 0/2_1H 1*3_1G <1*3_1G
G 2 1/4_1H 2*5_1G <3*6_1G
G 3 2*7_2E 3*6_1G
G 4 3/9_2D 4*8_1G
G 5 3/9_2D 5*10_1G <6*11_1G
G 6 5*12_2E 6*11_1G
G 7 5*14_3C 7*13_1G
G 9 7/16_2D 9*16_1G
P 1 0/2_1R 1*2_0+3/7_1D
P 2 1/4_1+3*5_0C 2/4_0+2/4_0D
P 3 2*9_3B 4/8_1D
P 4 3*9_2C 4/8_1D
P 5 4/11_2F 5*11_2C
Q 1 0/2_1R 1*2_0+3/7_1D
Q 2 1*4_1+3*7_1C 2/3_0+2/6_1F
Q 3 2*9_3B 4/8_1D
Q 4 3/9_2F 4/8_1D
Q 5 4/10_2F 5*10_2C
R 1 0/2_1T 1*2_0+3*7_1C
R 2 1/4_1+3*5_0B 2*4_1S
R 3 2/6_1F 4/6_0D
R 4 3*7_1C 4/6_0D
R 5 4/9_1F 5*9_1C
S 1 0/2_1U 1*2_0+1*4_1C
S 2 1*4_1C 2/3_0D
S 3 2/5_1F 3*5_1C
T 1 0/1_0+3*5_0B 1*1_0+3*7_1B
T 2 1/2_0+3*5_0B 2*2_0S
T 3 2/4_0F 3/4_0F
T 4 3/5_0F 4*5_0C
T 5 4/7_0F 5*7_0C
U 1 0/1_0F 1/1_0F
U 2 1/2_0F 2*2_0C
U 3 2/4_0F 3*4_0C
"""
wanted = {}


def ask(m, n, left, right, d):
    """Keep the strongest bound with these lengths, private bits and facts."""
    a, b = sorted([left, right])
    assert 0 <= m <= 29 and 0 <= n <= 61 and 0 <= d < m+n
    key = (m, n, *a, *b)
    wanted[key] = min(wanted.get(key, d), d)


def cut(s):
    x, op, y, h = re.fullmatch(r"(\d+)([*/])(\d+)_(\d+)", s).groups()
    return int(x), int(y), int(op == "*"), int(h)


def decode(a, i, word, gap=None):
    bit, r, s, d, v, _, _ = ends[a]
    b = word[-1]
    fact = word[0] if gap else None
    steps = word[1:-1] if fact else word[:-1]
    if not steps:
        assert fact == ">" and not r
        assert ends[b][:5] == (bit, i, gap, d+1, v)
        return
    xx = yy = 0
    parts = steps.split("+")
    for index, part in enumerate(parts):
        x, y, c, h = cut(part)
        assert x+y > c and (not c or min(x, y) > 0)
        l, t = (bit, 0, 0), (c, 0, 0)
        if fact:
            assert not r and x >= i and y >= gap and len(parts) == 1
            if fact == ">":
                l = (bit, i, gap)
            else:
                assert fact == "<"
                t = (c, x+1-i, y+1-gap)
        elif r:
            if r <= x:
                assert s <= y
                l = (bit, r, s)
                r = s = 0
            elif s <= y-c:
                r = s = 0
            else:
                r, s = r-x, s-y+c
        ask(x, y, l, t, h)
        bit = c
        xx += x
        yy += y-c
        d += c-h-(index > 0)
    assert (bit, r, s) == ends[b][:3] and d >= ends[b][3]
    assert 8*yy - 13*xx + ends[b][4] >= v
    assert xx <= 14 and yy-xx <= 9
    assert b not in "HG" or xx <= 9
    assert b not in "RSTU" or yy-xx <= 2
    return cut(parts[0])


def main():
    special = set()
    for row in rows.strip().splitlines():
        a, number, low, high, *exception = row.split()
        i = int(number)
        assert (a, i) not in special
        special.add((a, i))
        x, y, c, _ = decode(a, i, low)
        u, v, _, _ = decode(a, i, high)
        assert x < i <= u and v <= y-c+1
        if v == y-c+1:
            decode(a, i, exception.pop(), v)
        assert not exception
    assert len(special) == 69
    for a, va in ends.items():
        for i in range(1, 16):
            if (a, i) in special:
                continue
            g = (13*i+va[4]-1)//8
            p = (13*i+va[4]-2)//8
            ask(i, p, va[:3], (1, 0, 0), va[3])
            ask(i-1, g+1, va[:3], (1, 0, 0), va[3]+1)
        for b, vb in ends.items():
            if a > b:
                continue
            marked = va[1] or vb[1]
            for m in range(19 if a in "HG" and b in "HG" else 15, 30):
                n, slack = divmod(13*m+4+va[4]+vb[4], 8)
                bound = (8 if m < 19 else 2) if marked else 5
                if slack < bound:
                    assert n >= m+va[5]+vb[5]+va[6]*vb[6]
                    ask(m, n, va[:3], vb[:3], va[3]+vb[3])
    ask(4, 9, (0, 0, 0), (0, 0, 0), 1)
    assert len(wanted) == 898
    for key, h in sorted(wanted.items()):
        print(*key, h)


if __name__ == "__main__":
    main()
