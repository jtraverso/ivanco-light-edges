from fractions import Fraction as F
bad = []
for g in range(1, 400):
    n = max(2*g+13, 4*g+7) + 1
    for N in range(3, 2000):
        val = N * max(F(n - 8 - N), F(n - 15, 2))
        if not val > 12*g - 12:
            bad.append((g, N, val))
# per-hub lemma brute force
bad2 = []
for n in range(14, 60):
    for N in range(3, 40):
        for k in range(1, 120):
            m = max(3, n - k)
            if m > 5 or m > N:
                continue
            tau = F(6 - m, m)
            S = min(tau * k / 2, tau * (N - 1))
            fin = k - 6 - S
            if fin < n - 8 - N or fin < F(n - 15, 2):
                bad2.append((n, N, k))
# no-small case
bad3 = []
for g in range(1, 400):
    n = max(2*g+13, 4*g+7) + 1
    for d in range(6, 3*n):
        val = d * (max(n - d, d) - 6)
        if not val > 12*g - 12:
            bad3.append((g, d))
print(len(bad), bad[:5], len(bad2), bad2[:5], len(bad3), bad3[:5])
