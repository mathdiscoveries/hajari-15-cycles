#!/usr/bin/env python3
"""Hermetic exact replay of every computed number in `hajari-15-cycles`.

Uses only the Python standard library and exact integer / Fraction arithmetic
(`x // k` floor division toward minus infinity). Zero floats are used in any
verification predicate; floats appear only for final display formatting.

Reproduces and certifies from first principles (cross-checking against the
portable Hajari-only table `data/sweeps-k3-101.tsv`), emitting every manuscript
number and table via `ouropen_emit`:
  1. Floor-division identities, k = 3 orbits, and all 44,200 Matthews listed
     3-cycles across every odd k in 3..101.
  2. Exact 15-step orbit of -33 at k = 13 (Table 1 rows, parity word, remainders,
     non-membership in the 42 listed 3-cycles, 9 non-exact divisions, balance ratio).
  3. Exact 15-step orbit of -43 at k = 15 (smallest family member j = 3, c = 2).
  4. Symbolic polynomial cascade of x_0..x_15 in (j, k, c) (Figure 2 famPoly rows
     and Table 2 ten carries), period primitivity, window coverage, and exact
     converse box check over 473,536 triples.
  5. Exhaustive exact verification of all 735,691 family members across odd
     15 <= k <= 1,001, plus pure-kernel odd-range sweep sizes for k <= 15.
  6. Exhaustive live negative sweeps:
     - over [-2(k-1)k^2, -1] for odd 3 <= k <= 25;
     - over all odd starts in (-2(k-1)k, 0) for ALL 50 odd moduli 3 <= k <= 101
       (exhaustive for all b >= 2a negative cycles via Proposition 4(2)), cross-checked
       row-by-row against `data/sweeps-k3-101.tsv`, certifying E_{>=2}(101) = 100,
       lengths 15..135 at k = 101 (witness -211 of period 135), b = 2a on every
       found cycle, and exact Fraction ratio bracket 64/10000 <= E_{>=2}(k)/k^2 <= 114/10000
       for 33 <= k <= 101.
  7. Exhaustive live negative sweep over [-10^6, -1] for k in {3, 5, 7, 9, 11}
     (certifying only Matthews's listed 3-cycles intersect [-10^6, -1]), paired with
     exact pure-integer derivation (zero floats) of the five b < 2a length floors
     outside [-10^6, -1], PLUS exhaustive live positive-start sweep over [1, 10^5]
     for all 50 odd moduli 3 <= k <= 101 (strong induction to 0; 0 positive cycles).
  8. Four negative-mutation controls and verbatim Section 1 Python box check.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from pathlib import Path

# First Party
from ouropen_emit import Emitter

DATA = Path('data')


def format_tex_int(n: int) -> str:
    """Group digits in threes, including four-digit integers (`5{,}544`),
    matching the Lean-pinned theorem statements."""
    sign = '-' if n < 0 else ''
    return sign + f'{abs(n):,}'.replace(',', '{,}')


class GroupedEmitter(Emitter):
    """Emitter whose integer values render with `format_tex_int`."""

    def emit(self, key, value, **kwargs):
        plain_int = isinstance(value, int) and not isinstance(value, bool)
        if plain_int and kwargs.get('tex') is None and not kwargs.get('fmt'):
            kwargs['tex'] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def t_step(x: int, k: int) -> int:
    """One exact step of Hajari's map t_k using integer floor division."""
    if x & 1:
        return (k * k - 1) * x
    return x // k


def orbit(x0: int, k: int, steps: int) -> list[int]:
    """Return [x0, t_k(x0), ..., t_k^steps(x0)]."""
    seq = [x0]
    x = x0
    for _ in range(steps):
        x = t_step(x, k)
        seq.append(x)
    return seq


def in_family(j: int, c: int, k: int) -> bool:
    """Exact membership predicate for the two-parameter 15-cycle family."""
    return (
        k % 2 == 1
        and j % 2 == 1
        and c % 2 == 0
        and j >= 3
        and c >= 2
        and max(5 * j, 5 * c + 3) <= k <= 9 * j - 4
    )


def family_count_formula(k: int) -> tuple[int, int, int]:
    """Exact closed form (J(k), C(k), F(k)) for odd k >= 3."""
    if k < 15 or k % 2 == 0:
        return (0, 0, 0)
    m_lo = (k - 5 + 17) // 18  # ceil((k - 5) / 18)
    m_hi = (k - 5) // 10       # floor((k - 5) / 10)
    j_cnt = max(0, m_hi - m_lo + 1)
    c_cnt = (k - 3) // 10      # floor((k - 3) / 10)
    return (j_cnt, c_cnt, j_cnt * c_cnt)


class SymPoly:
    """Polynomial in k whose coefficients are affine-linear forms a*j + b*c + d."""

    def __init__(self, coef: dict[int, tuple[int, int, int]]):
        self.coef = {e: v for e, v in coef.items() if v != (0, 0, 0)}

    def times_k2_minus_1(self) -> 'SymPoly':
        out: dict[int, tuple[int, int, int]] = {}
        for e, (a, b, d) in self.coef.items():
            for e2, sgn in ((e + 2, 1), (e, -1)):
                a0, b0, d0 = out.get(e2, (0, 0, 0))
                out[e2] = (a0 + sgn * a, b0 + sgn * b, d0 + sgn * d)
        return SymPoly(out)

    def remainder(self) -> tuple[int, int, int]:
        return self.coef.get(0, (0, 0, 0))

    def floor_div_k(self, carry: int) -> 'SymPoly':
        out = {e - 1: v for e, v in self.coef.items() if e >= 1}
        a, b, d = out.get(0, (0, 0, 0))
        out[0] = (a, b, d + carry)
        return SymPoly(out)

    def parity(self) -> int:
        """Exact parity for every odd k, odd j, and even c."""
        return sum(a + d for a, _b, d in self.coef.values()) & 1

    def eval_at(self, j: int, k: int, c: int) -> int:
        return sum((a * j + b * c + d) * (k ** e) for e, (a, b, d) in self.coef.items())

    def __eq__(self, other: object) -> bool:
        return isinstance(other, SymPoly) and self.coef == other.coef


def fmt_linear_tex(a: int, b: int, d: int) -> str:
    """Format a*j + b*c + d cleanly for LaTeX math mode."""
    if b == 0 and a < 0 and d > 0:
        mag = abs(a)
        jterm = 'j' if mag == 1 else f'{mag}j'
        return f'{d} - {jterm}'
    parts: list[str] = []
    for coef, var in ((a, 'j'), (b, 'c'), (d, '')):
        if coef == 0:
            continue
        mag = abs(coef)
        term = var if (mag == 1 and var) else f'{mag}{var}'
        if not parts:
            parts.append(('-' if coef < 0 else '') + term)
        else:
            parts.append(('- ' if coef < 0 else '+ ') + term)
    return ' '.join(parts) if parts else '0'


def fmt_sympoly_tex(poly: SymPoly) -> str:
    """Render a SymPoly in descending powers of k for LaTeX math mode."""
    terms: list[str] = []
    for e in sorted(poly.coef.keys(), reverse=True):
        a, b, d = poly.coef[e]
        nz = sum(1 for v in (a, b, d) if v != 0)
        lin = fmt_linear_tex(a, b, d)
        kpow = '' if e == 0 else ('k' if e == 1 else f'k^{e}')
        if e == 0:
            if not terms:
                terms.append(lin)
            elif nz == 1 and lin.startswith('-'):
                terms.append('- ' + lin[1:])
            elif nz == 1:
                terms.append('+ ' + lin)
            else:
                terms.append(f'+ ({lin})')
        else:
            if nz == 1:
                if not terms:
                    terms.append(f'{lin}{kpow}')
                elif lin.startswith('-'):
                    terms.append(f'- {lin[1:]}{kpow}')
                else:
                    terms.append(f'+ {lin}{kpow}')
            else:
                if not terms:
                    terms.append(f'({lin}){kpow}')
                else:
                    terms.append(f'+ ({lin}){kpow}')
    return ' '.join(terms)


def check_section1_listed_and_k3(e: GroupedEmitter) -> dict[int, int]:
    e.check('floor_pos_7_2', 7 // 2 == 3)
    e.check('floor_neg_7_2', (-7) // 2 == -4)
    e.check('floor_neg_5544_13', (-5544) // 13 == -427)
    e.check('floor_neg_418_13', (-418) // 13 == -33)
    e.check('floor_neg_11911368_13', (-11911368) // 13 == -916260)

    pos7 = orbit(7, 3, 6)
    e.check('k3_pos_orbit_7', pos7 == [7, 56, 18, 6, 2, 0, 0])
    neg3 = orbit(-3, 3, 3)
    neg5 = orbit(-5, 3, 3)
    e.check('k3_listed_neg3', neg3 == [-3, -24, -8, -3])
    e.check('k3_listed_neg5', neg5 == [-5, -40, -14, -5])

    total_listed = 0
    moduli_count = 0
    bad = 0
    listed_by_k: dict[int, int] = {}
    for k in range(3, 102, 2):
        moduli_count += 1
        expected = (k * k - 1) // 4
        cycles = set()
        for i in range(1, k - 1, 2):
            for s in range((k - 1) // 2 + 1):
                x0 = -(k * i + 2 * s)
                x1 = -(k * i + 2 * s) * (k * k - 1)
                x2 = -k * k * i - 2 * s * k + i
                seq = orbit(x0, k, 3)
                if not (
                    seq == [x0, x1, x2, x0]
                    and (x0 & 1) == 1
                    and (x1 & 1) == 0
                    and (x2 & 1) == 0
                    and x1 != x0
                    and x2 != x0
                ):
                    bad += 1
                cycles.add(frozenset((x0, x1, x2)))
        e.check(f'listed_count_k{k}', len(cycles) == expected)
        total_listed += len(cycles)
        listed_by_k[k] = len(cycles)

    e.check('listed_zero_failures', bad == 0)
    e.emit('listed_moduli_101', moduli_count, note='odd moduli in [3, 101]')
    e.emit('listed_total_101', total_listed, note='sum of (k^2-1)/4 for odd 3 <= k <= 101')
    e.emit('listed_k3', listed_by_k[3], auxiliary=True)
    e.emit('listed_k13', listed_by_k[13], auxiliary=True)
    e.emit('listed_k15', listed_by_k[15], auxiliary=True)
    e.emit('listed_k101', listed_by_k[101], auxiliary=True)
    print(f'Section 1: {total_listed} listed 3-cycles across {moduli_count} odd moduli (3 <= k <= 101), 0 failures')
    return listed_by_k


def check_section2_k13_and_k15(e: GroupedEmitter) -> None:
    # k = 13 counterexample (-33)
    k = 13
    m13 = k * k - 1
    seq = orbit(-33, k, 15)
    word = ''.join('O' if (x & 1) else 'E' for x in seq[:-1])
    e.check('k13_returns', seq[-1] == -33)
    e.check('k13_primitive_15', len(set(seq[:-1])) == 15)
    e.check('k13_word', word == 'OEOEOEOEOEEEEEE')
    e.check('k13_unique_min', all(abs(seq[0]) < abs(x) for x in seq[1:15]))

    peak13 = min(seq[:-1])
    e.check('k13_peak_at_9', seq[9] == peak13)
    remainders13 = []
    table_lines = []
    for idx in range(15):
        x, y = seq[idx], seq[idx + 1]
        if x & 1:
            move = rf'$\times {m13}$'
            rem_cell = '---'
        else:
            r = x - k * y
            e.check(f'k13_rem_step{idx+1}', 0 <= r < k)
            remainders13.append(r)
            move = rf'$\lfloor \cdot / {k} \rfloor$'
            rem_cell = f'${r}$'
        table_lines.append(
            f'${idx + 1}$ & ${format_tex_int(x)}$ & {move} & ${format_tex_int(y)}$ & {rem_cell} \\\\'
        )
    e.check('k13_remainders_exact', remainders13 == [7, 11, 7, 5, 0, 12, 6, 4, 12, 11])
    nonexact_divs = sum(1 for r in remainders13 if r > 0)
    e.check('k13_nonexact_divs', nonexact_divs == 9)
    e.emit_table('k13_rows', '\n'.join(table_lines))

    listed13 = set()
    for i in range(1, k - 1, 2):
        for s in range((k - 1) // 2 + 1):
            listed13.update(orbit(-(k * i + 2 * s), k, 2))
    e.check('k13_unlisted', all(x not in listed13 for x in seq[:-1]))

    neg25 = orbit(-25, 13, 3)
    e.check('k13_listed_neg25', neg25 == [-25, -4200, -324, -25] and -25 in listed13)

    ratio = Fraction(m13 ** 5, k ** 10)
    recip = Fraction(k ** 10, m13 ** 5)
    e.emit('k13_mult', seq[1] // seq[0], note='odd-step multiplier at k=13')
    e.emit('k13_x1', seq[1], note='t_13(-33)')
    e.emit('k13_x2', seq[2], note='t_13^2(-33)')
    e.emit('k13_x14', seq[14], note='t_13^14(-33)')
    e.emit('k13_peak', peak13, note='peak iterate x_9 at k=13')
    e.emit('k13_peak_abs', abs(peak13), note='greatest magnitude |x_9| at k=13')
    e.emit('k13_nonexact_divs', nonexact_divs, note='number of non-exact divisions on the -33 loop')
    e.emit('k13_listed25_x1', neg25[1], note='t_13(-25)')
    e.emit('k13_listed25_x2', neg25[2], note='t_13^2(-25)')
    e.emit('k13_ratio_6', float(ratio), fmt='.6f', note='168^5 / 13^10')
    e.emit('k13_recip_6', float(recip), fmt='.6f', note='13^10 / 168^5')
    print(f'Section 2 (k=13): -33 -> peak {peak13}, {nonexact_divs}/10 non-exact, 168^5/13^10 = {float(ratio):.6f}, recip = {float(recip):.6f}')

    # k = 15 smallest family member (-43)
    k15, j15, c15 = 15, 3, 2
    e.check('k15_in_family', in_family(j15, c15, k15))
    x0_15 = -(j15 * k15 - c15)
    seq15 = orbit(x0_15, k15, 15)
    word15 = ''.join('O' if (x & 1) else 'E' for x in seq15[:-1])
    e.check('k15_returns', seq15[-1] == x0_15)
    e.check('k15_primitive_15', len(set(seq15[:-1])) == 15)
    e.check('k15_word', word15 == 'OEOEOEOEOEEEEEE')
    e.check('k15_unique_min', all(abs(seq15[0]) < abs(x) for x in seq15[1:15]))
    rems15 = [seq15[i] - k15 * seq15[i + 1] for i in range(15) if (seq15[i] & 1) == 0]
    e.check('k15_remainders_exact', rems15 == [13, 13, 3, 5, 10, 12, 12, 6, 4, 13])

    e.emit('k15_mult', seq15[1] // seq15[0], note='odd-step multiplier at k=15')
    for idx in range(1, 15):
        e.emit(f'k15_x{idx}', seq15[idx], note=f'orbit_15(-43)[{idx}]')
    print(f'Section 2 (k=15): {x0_15} -> peak {seq15[9]}, remainders {rems15}')


def check_section3_symbolic_family(e: GroupedEmitter) -> None:
    carries_spec = [-1, -1, 0, 0, -1, 0, 0, -2, -1, 0]
    sym = SymPoly({1: (-1, 0, 0), 0: (0, 1, 0)})
    x0_sym = sym
    polys: list[tuple[int, str, SymPoly]] = []
    parities: list[str] = []
    conds: list[tuple[int, tuple[int, int, int], int]] = []
    carry_idx = 0

    for step in range(15):
        p = sym.parity()
        p_lbl = 'O' if p else 'E'
        polys.append((step, p_lbl, sym))
        parities.append(p_lbl)
        if p == 1:
            sym = sym.times_k2_minus_1()
        else:
            rem = sym.remainder()
            m = carries_spec[carry_idx]
            conds.append((step, rem, m))
            sym = sym.floor_div_k(m)
            carry_idx += 1
    polys.append((15, 'O', sym))

    e.check('sym_ten_carries', carry_idx == 10)
    e.check('sym_x15_eq_x0', sym == x0_sym)
    word = ''.join(parities)
    e.check('sym_parity_word', word == 'OEOEOEOEOEEEEEE')
    for d in (1, 3, 5):
        e.check(f'sym_nonperiodic_{d}', word != word[d:] + word[:d])

    for kk, jj, cc in ((15, 3, 2), (45, 7, 4), (101, 13, 2)):
        num_seq = orbit(-(jj * kk - cc), kk, 15)
        e.check(
            f'sym_matches_numeric_{kk}_{jj}_{cc}',
            all(poly.eval_at(jj, kk, cc) == num_seq[idx] for idx, _, poly in polys),
        )

    fampoly_lines = []
    for idx, p_lbl, poly in polys:
        expr = fmt_sympoly_tex(poly)
        if idx == 15:
            expr = f'{expr} = x_0'
        fampoly_lines.append(f'$x_{{{idx}}}$ & $\\mathrm{{{p_lbl}}}$ & ${expr}$ \\\\')
    e.emit_table('fampoly_rows', '\n'.join(fampoly_lines))

    carry_lines = []
    for step, (a, b, d), m in conds:
        rem_tex = fmt_linear_tex(a, b, d)
        lo_tex = '0' if m == 0 else ('-k' if m == -1 else f'{m}k')
        hi_tex = '0' if (m + 1) == 0 else ('k' if (m + 1) == 1 else f'{m + 1}k')
        carry_lines.append(
            f'$x_{{{step}}}$ & ${rem_tex}$ & ${lo_tex} \\le {rem_tex} < {hi_tex}$ & ${m}$ \\\\'
        )
    e.emit_table('carry_rows', '\n'.join(carry_lines))

    agree = differ = members = 0
    for k in range(1, 302, 2):
        for j in range(-11, 100, 2):
            for c in range(-12, 99, 2):
                all_ten = all(m * k <= a * j + b * c + d < (m + 1) * k for _s, (a, b, d), m in conds)
                stated = in_family(j, c, k)
                if all_ten == stated:
                    agree += 1
                else:
                    differ += 1
                if stated:
                    members += 1
    e.check('converse_box_zero_diff', differ == 0)
    e.emit('converse_box_triples', agree, note='odd k 1..301 x odd j -11..99 x even c -12..98')
    e.emit('converse_box_members', members, note='valid family triples inside converse box')

    windows = [(5 * j, 9 * j - 4) for j in range(3, 31, 2)]
    gaps = [(a, b) for (_, a), (b, _) in zip(windows, windows[1:]) if b > a + 2]
    e.check('window_coverage_no_gaps', gaps == [])

    err_frac = Fraction(11, 9) * Fraction(1, 10) + Fraction(2, 45) * Fraction(12, 10)
    e.check('linear_error_frac', err_frac == Fraction(158, 900) and err_frac <= Fraction(9, 50))
    e.check('scaled_error_41', Fraction(225) * Fraction(9, 50) == Fraction(81, 2) and Fraction(81, 2) <= 41)
    e.emit('err_num_158', err_frac.numerator * 2, note='158 in 158/900')
    e.emit('err_den_900', err_frac.denominator * 2, note='900 in 158/900')
    e.emit('asym_1_225_5', float(Fraction(1, 225)), fmt='.5f', note='1/225 rounded to 5 decimals')
    print(f'Section 3: symbolic x15==x0 verified; converse box {agree} agree, {differ} differ ({members} members)')


def check_section4_family_to_1001_and_odd_ranges(e: GroupedEmitter) -> dict[int, int]:
    for k in (3, 5, 7, 9, 11, 13, 15):
        odd_mags = [m for m in range(1, 2 * (k - 1) * k, 2)]
        e.emit(f'odd_starts_k{k}', len(odd_mags), note=f'odd magnitudes in (0, 2(k-1)k) at k={k}')

    total = 0
    bad = 0
    c201 = c401 = 0
    fam_by_k: dict[int, int] = {}

    for k in range(13, 1002, 2):
        m = k * k - 1
        j_lo = max(3, (k + 4 + 8) // 9)
        if j_lo % 2 == 0:
            j_lo += 1
        j_hi = k // 5
        c_hi = (k - 3) // 5

        count_k = 0
        starts_k = set()
        for j in range(j_lo, j_hi + 1, 2):
            for c in range(2, c_hi + 1, 2):
                x0 = -(j * k - c)
                starts_k.add(x0)
                x = x0
                min_abs = -x0
                ok = True
                for step in range(15):
                    x = m * x if (x & 1) else x // k
                    if step < 14 and (x == x0 or -x <= min_abs):
                        ok = False
                        break
                if not ok or x != x0:
                    bad += 1
                count_k += 1

        _jc, _cc, f_cnt = family_count_formula(k)
        e.check(f'family_formula_k{k}', count_k == f_cnt and len(starts_k) == count_k)
        if k >= 15:
            e.check(f'family_pos_k{k}', count_k >= 1)
        fam_by_k[k] = count_k
        total += count_k
        if k == 201:
            c201 = total
        elif k == 401:
            c401 = total

    e.check('family_all_735691_zero_failures', bad == 0)
    e.emit('family_cum_201', c201, note='cumulative family cycles for odd 15 <= k <= 201')
    e.emit('family_cum_401', c401, note='cumulative family cycles for odd 15 <= k <= 401')
    e.emit('family_total_1001', total, note='cumulative family cycles for odd 15 <= k <= 1001')
    print(f'Section 4: verified {total} family cycles (k <= 201: {c201}, k <= 401: {c401}), 0 failures')
    return fam_by_k


def parse_sweeps_tsv(path: Path) -> list[dict[str, int]]:
    rows = []
    for line in path.read_text(encoding='utf-8').splitlines():
        s = line.strip()
        if not s or s.startswith('#') or s.startswith('k\t'):
            continue
        parts = s.split('\t')
        rows.append({
            'k': int(parts[0]),
            'odd_bound': int(parts[1]),
            'even_bound': int(parts[2]),
            'listed': int(parts[3]),
            'family': int(parts[4]),
            'extra': int(parts[5]),
            'min_extra_len': int(parts[6]),
            'max_extra_len': int(parts[7]),
            'all_b_eq_2a': int(parts[8]),
        })
    return rows


def sweep_odd_bound(k: int) -> tuple[list[tuple[int, int, int, int]], list[tuple[int, int, int, int]]]:
    """Exhaustive exact sweep over all odd starts in (-2(k-1)k, 0).

    By Proposition 4(2) (proved in Lean 4), every negative cycle of t_k with
    a >= 1 odd steps and b >= 2a even steps contains an odd negative element z
    with |z| < 2(k - 1)k, so its odd element of smallest magnitude lies in this
    sweep. For odd x, t_k(x) = (k^2 - 1)*x is always even and cannot trigger
    the odd descent test, so the 80-step fast path skips allocation on orbits
    that descend below mag; any remaining orbit is replayed step-by-step from
    -mag with an exact visited set.
    """
    m = k * k - 1
    max_odd = 2 * (k - 1) * k - 1
    seen: set[tuple[int, int, int, int]] = set()
    for mag in range(1, max_odd + 1, 2):
        q, r = divmod(mag, k)
        if (q & 1) and 1 <= q <= k - 2 and (r & 1) == 0:
            x0 = -mag
            x1 = m * x0
            x2 = x1 // k
            assert x2 // k == x0
            seen.add((x0, 3, 1, 2))
            continue
        x = (m * (-mag)) // k
        for _ in range(80):
            if x & 1:
                if -x < mag:
                    break
                x = (m * x) // k
            else:
                x //= k
        else:
            x = -mag
            visited: set[int] = set()
            while True:
                if (x & 1) and -x < mag:
                    break
                if x in visited:
                    cyc = []
                    y = x
                    while True:
                        cyc.append(y)
                        y = m * y if (y & 1) else y // k
                        if y == x:
                            break
                    least = max(cyc)
                    a_odd = sum(1 for z in cyc if z & 1)
                    b_even = len(cyc) - a_odd
                    seen.add((least, len(cyc), a_odd, b_even))
                    break
                visited.add(x)
                x = m * x if (x & 1) else x // k
    listed = sorted(c for c in seen if c[1] == 3)
    extra = sorted(c for c in seen if c[1] != 3)
    return listed, extra


def sweep_neg_range(k: int, bound: int) -> set[tuple[int, int]]:
    """Exhaustive exact negative sweep over [-bound, -1] for odd k >= 3.

    Every even negative integer x <= -2 satisfies |t_k(x)| = ceil(|x|/k) < |x|,
    so the minimum-magnitude element of any negative cycle intersecting
    [-bound, -1] is an odd integer -s with 1 <= s <= bound. For odd x with
    -x >= s, t_k(x) = (k^2 - 1)*x has strictly larger magnitude, so the 60-step
    fast path skips allocation on orbits dropping below s; any remaining orbit
    replays step-by-step from -s with an exact visited set.
    """
    m = k * k - 1
    found: set[tuple[int, int]] = set()
    for s in range(1, bound + 1, 2):
        x = (m * (-s)) // k
        for _ in range(60):
            if -x < s:
                break
            x = (m * x) // k if (x & 1) else x // k
        else:
            x = -s
            visited: set[int] = set()
            while True:
                if -x < s:
                    break
                if x in visited:
                    cyc = []
                    y = x
                    while True:
                        cyc.append(y)
                        y = m * y if (y & 1) else y // k
                        if y == x:
                            break
                    found.add((max(cyc), len(cyc)))
                    break
                visited.add(x)
                x = m * x if (x & 1) else x // k
    return found


def sweep_positive_range(k: int, bound: int, max_steps: int = 200000) -> int:
    """Exhaustive exact positive-start sweep over [1, bound] for odd k >= 3.

    Every even positive s >= 2 satisfies t_k(s) = s // k < s. Verifying that
    every odd 1 <= s <= bound reaches an integer 0 <= x < s establishes by
    strong induction that every x in [1, bound] reaches 0 (zero positive cycles,
    zero unresolved orbits). Returns the maximum descent step count observed.
    """
    m = k * k - 1
    worst = 0
    for s in range(1, bound + 1, 2):
        x = (m * s) // k
        steps = 2
        while x >= s:
            if x & 1:
                x = (m * x) // k
                steps += 2
            else:
                x //= k
                steps += 1
            if steps > max_steps:
                raise RuntimeError(f'unresolved positive orbit k={k}, s={s}')
        assert 0 <= x < s
        if steps > worst:
            worst = steps
    return worst


def exact_b_lt_2a_floor(k: int, s_min: int) -> int:
    """Exact pure-integer lower bound on length L = a + b of any negative cycle
    with b = 2a - d < 2a (d >= 1) whose even states all satisfy |e| > s_min.

    Zero floats: tests the exact integer inequalities
      (k^2 - 1)^a * k^d <= (k^2)^a
      (k^2)^a * s_min^b <= (k^2 - 1)^a * k^d * (s_min + k - 1)^b.
    """
    k2 = k * k
    km = k2 - 1
    sk = s_min + k - 1
    best_l: int | None = None
    d = 1
    kd = k
    a = 1
    km_a = km
    k2_a = k2
    while True:
        while k2_a < km_a * kd:
            a += 1
            km_a *= km
            k2_a *= k2
        if best_l is not None and 3 * a - d >= best_l:
            break
        aa = a
        kma = km_a
        k2a = k2_a
        while True:
            b = 2 * aa - d
            if b >= 1:
                length = 3 * aa - d
                if best_l is not None and length >= best_l:
                    break
                if k2a * (s_min ** b) <= kma * kd * (sk ** b):
                    best_l = length
                break
            aa += 1
            kma *= km
            k2a *= k2
        d += 1
        kd *= k
    assert best_l is not None
    return best_l


def check_section5_sweeps_and_floors(
    e: GroupedEmitter, fam_by_k: dict[int, int]
) -> None:
    # 1. Full even-range sweep [-2(k-1)k^2, -1] for odd 3 <= k <= 25
    even_extra_25: dict[int, list[tuple[int, int, int, int]]] = {}
    swept_counts: dict[int, int] = {}
    for k in range(3, 26, 2):
        m = k * k - 1
        bound = 2 * (k - 1) * k * k
        seen_cycles: set[tuple[int, int, int, int]] = set()
        tested = 0
        for s in range(1, bound + 1):
            tested += 1
            x = -s
            visited: set[int] = set()
            while True:
                if -x < s:
                    break
                if x in visited:
                    cyc = []
                    y = x
                    while True:
                        cyc.append(y)
                        y = m * y if (y & 1) else y // k
                        if y == x:
                            break
                    least = max(cyc)
                    a_odd = sum(1 for z in cyc if z & 1)
                    b_even = len(cyc) - a_odd
                    seen_cycles.add((least, len(cyc), a_odd, b_even))
                    break
                visited.add(x)
                x = m * x if (x & 1) else x // k
        even_extra_25[k] = sorted(c for c in seen_cycles if c[1] != 3)
        swept_counts[k] = tested

    # 2. Exhaustive odd-range sweep (-2(k-1)k, 0) for ALL 50 odd moduli 3 <= k <= 101
    tsv_rows = parse_sweeps_tsv(DATA / 'sweeps-k3-101.tsv')
    e.check('sweeps_tsv_50_moduli', len(tsv_rows) == 50)
    by_k_tsv = {r['k']: r for r in tsv_rows}
    live_by_k: dict[int, dict[str, int]] = {}
    k101_extras: list[tuple[int, int, int, int]] = []

    for k in range(3, 102, 2):
        listed, extra = sweep_odd_bound(k)
        expected_listed = (k * k - 1) // 4
        _, _, expected_fam = family_count_formula(k)
        all_cycles = listed + extra
        all_bal = all(b == 2 * a and ln == 3 * a for _, ln, a, b in all_cycles)
        min_el = min((c[1] for c in extra), default=0)
        max_el = max((c[1] for c in extra), default=0)

        e.check(f'odd_sweep_listed_k{k}', len(listed) == expected_listed)
        e.check(f'odd_sweep_b_eq_2a_k{k}', all_bal)
        e.check(f'odd_sweep_ge_family_k{k}', k < 15 or len(extra) >= expected_fam)
        if k <= 25:
            e.check(f'odd_matches_even_sweep_k{k}', extra == even_extra_25[k])

        row = by_k_tsv[k]
        e.check(f'tsv_matches_live_k{k}', (
            row['odd_bound'] == 2 * (k - 1) * k
            and row['even_bound'] == 2 * (k - 1) * k * k
            and row['listed'] == len(listed)
            and row['family'] == expected_fam
            and row['extra'] == len(extra)
            and row['min_extra_len'] == min_el
            and row['max_extra_len'] == max_el
            and row['all_b_eq_2a'] == 1
        ))
        live_by_k[k] = {
            'k': k,
            'even_bound': 2 * (k - 1) * k * k,
            'listed': len(listed),
            'family': expected_fam,
            'extra': len(extra),
            'min_extra_len': min_el,
            'max_extra_len': max_el,
        }
        if k == 101:
            k101_extras = extra

    # Explicit verification of longest k = 101 cycle (-211, period 135)
    longest_101 = [c for c in k101_extras if c[1] == live_by_k[101]['max_extra_len']]
    e.check('k101_longest_witness_neg211', longest_101 == [(-211, 135, 45, 90)])

    e.emit('sweep_bound_25', swept_counts[25], note='starts tested in [-2(25-1)25^2, -1]')
    e.emit('ek_17', len(even_extra_25[17]), auxiliary=True)
    e.emit('ek_19', len(even_extra_25[19]), auxiliary=True)
    e.emit('ek_21', len(even_extra_25[21]), auxiliary=True)
    e.emit('ek_23', len(even_extra_25[23]), auxiliary=True)
    e.emit('ek_25', len(even_extra_25[25]), auxiliary=True)

    k23_non15 = [c for c in even_extra_25[23] if c[1] != 15]
    k25_24 = [c for c in even_extra_25[25] if c[1] == 24]
    k25_27 = [c for c in even_extra_25[25] if c[1] == 27]
    e.check('sweep_k23_k25_non15', len(k23_non15) == 1 and len(k25_24) == 1 and len(k25_27) == 1)
    e.emit('k17_s1', even_extra_25[17][0][0], note='first extra start at k=17')
    e.emit('k17_s2', even_extra_25[17][1][0], note='second extra start at k=17')
    e.emit('k19_s1', even_extra_25[19][0][0], note='extra start at k=19')
    e.emit('k21_s1', even_extra_25[21][0][0], note='first extra start at k=21')
    e.emit('k21_s2', even_extra_25[21][1][0], note='second extra start at k=21')
    e.emit('k23_len24_len', k23_non15[0][1], note='non-15 cycle length at k=23')
    e.emit('k23_len24_start', k23_non15[0][0], note='24-cycle start at k=23')
    e.emit('k25_len24_start', k25_24[0][0], note='24-cycle start at k=25')
    e.emit('k25_len27_len', k25_27[0][1], note='27-cycle length at k=25')
    e.emit('k25_len27_start', k25_27[0][0], note='27-cycle start at k=25')

    # Exact Fraction ratio bounds over 33 <= k <= 101 (ZERO FLOATS in predicates!)
    big = [live_by_k[k] for k in range(33, 102, 2)]
    lo_row = min(big, key=lambda r: Fraction(r['extra'], r['k'] * r['k']))
    hi_row = max(big, key=lambda r: Fraction(r['extra'], r['k'] * r['k']))
    lo_rat = Fraction(lo_row['extra'], lo_row['k'] * lo_row['k'])
    hi_rat = Fraction(hi_row['extra'], hi_row['k'] * hi_row['k'])
    lo_band_frac = Fraction(64, 10000)
    hi_band_frac = Fraction(114, 10000)
    e.check('ek_ratio_exact_fraction_bounds', lo_band_frac <= lo_rat <= hi_rat <= hi_band_frac)

    k_top = tsv_rows[-1]['k']
    j101, c101, f101 = family_count_formula(k_top)
    e.emit('max_sweep_bound_101', live_by_k[101]['even_bound'], note='2*(101-1)*101^2')
    e.emit('k101_max_len', live_by_k[101]['max_extra_len'], note='maximum b >= 2a cycle length at k=101 (witness -211)')
    e.emit('k101_max_start', longest_101[0][0], note='minimum-magnitude start of longest b >= 2a cycle at k=101')
    e.emit('j_lo_101', (k_top + 4) / 9.0, fmt='.2f', note='(k+4)/9 at max swept k=101')
    e.emit('j_hi_101', k_top / 5.0, fmt='.2f', note='k/5 at max swept k=101')
    e.emit('c_hi_101', (k_top - 3) / 5.0, fmt='.2f', note='(k-3)/5 at max swept k=101')
    e.emit('j_count_101', j101, note='J(101)')
    e.emit('c_count_101', c101, note='C(101)')
    e.emit('fam_k101', f101, note='F(101)')
    e.emit('ek_101', live_by_k[101]['extra'], note='E_{>=2}(101) from live exhaustive sweep')
    e.emit('ek_min_k', lo_row['k'], note='minimizer k in [33, 101]')
    e.emit('ek_min_val', lo_row['extra'], note='E_{>=2}(61) from live exhaustive sweep')
    e.emit('ek_min_ratio_5', float(lo_rat), fmt='.5f', note='24/61^2')
    e.emit('ek_max_k', hi_row['k'], note='maximizer k in [33, 101]')
    e.emit('ek_max_val', hi_row['extra'], note='E_{>=2}(95) from live exhaustive sweep')
    e.emit('ek_max_ratio_5', float(hi_rat), fmt='.5f', note='102/95^2')
    e.emit('ek_band_lo', float(lo_band_frac), fmt='.4f', note='exact lower rational bracket 64/10000')
    e.emit('ek_band_hi', float(hi_band_frac), fmt='.4f', note='exact upper rational bracket 114/10000')
    e.emit('ek_min_vs_fam', float(lo_rat * 225), fmt='.1f', note='(24/61^2) / (1/225)')
    e.emit('ek_max_vs_fam', float(hi_rat * 225), fmt='.1f', note='(102/95^2) / (1/225)')

    # 3. Live exhaustive negative sweep [-10^6, -1] for k in {3, 5, 7, 9, 11}
    #    paired with exact pure-integer b < 2a length floors outside [-10^6, -1]
    s_min = 10 ** 6
    floors: dict[int, int] = {}
    for k in (3, 5, 7, 9, 11):
        found_1m = sweep_neg_range(k, s_min)
        listed_starts_k = {
            (-(k * i + 2 * s), 3)
            for i in range(1, k - 1, 2)
            for s in range((k - 1) // 2 + 1)
        }
        e.check(f'neg_1e6_only_listed_k{k}', found_1m == listed_starts_k)
        fl = exact_b_lt_2a_floor(k, s_min)
        floors[k] = fl
        e.emit(f'floor_k{k}', fl, note=f'exact pure-integer b < 2a length floor at k={k} outside 10^6')

    # 4. Live exhaustive positive-start sweep [1, 10^5] for ALL 50 odd moduli 3 <= k <= 101
    pos_bound = 10 ** 5
    pos_worst_steps = 0
    for k in range(3, 102, 2):
        w = sweep_positive_range(k, pos_bound)
        e.check(f'pos_1e5_all_reach_zero_k{k}', w >= 2)
        if w > pos_worst_steps:
            pos_worst_steps = w

    # Emit Table 3 rows (selected moduli 11, 13, 15, 45, 61, 95, 101, 201, 401, 1001)
    table_ks = (11, 13, 15, 45, 61, 95, 101, 201, 401, 1001)
    t3_lines = []
    for k in table_ks:
        listed = (k * k - 1) // 4
        fk = fam_by_k.get(k, family_count_formula(k)[2])
        fk_ratio = f'{fk / (k * k):.5f}'
        if k in live_by_k:
            ek = live_by_k[k]['extra']
            ek_cell = f'${format_tex_int(ek)}$'
            ek_ratio_cell = f'${ek / (k * k):.4f}$'
        else:
            ek_cell = '---'
            ek_ratio_cell = '---'
        t3_lines.append(
            f'${format_tex_int(k)}$ & ${format_tex_int(listed)}$ & ${format_tex_int(fk)}$ & '
            f'{ek_cell} & ${fk_ratio}$ & {ek_ratio_cell} \\\\'
        )
    e.emit_table('growth_rows', '\n'.join(t3_lines))
    print(
        f'Section 5: live 50-modulus odd sweep matches sweeps-k3-101.tsv; '
        f'E(101)={live_by_k[101]["extra"]}, max_len={live_by_k[101]["max_extra_len"]}; '
        f'neg 10^6 (k<=11) listed-only, floors={floors}; '
        f'pos 10^5 (all 50 odd k) 0 cycles (max descent steps={pos_worst_steps})'
    )


def check_section6_controls_and_box1(e: GroupedEmitter) -> None:
    caught = 0
    total_controls = 4

    def t_trunc(x: int, k: int) -> int:
        if x & 1:
            return (k * k - 1) * x
        return -(abs(x) // k) if x < 0 else x // k

    x = -33
    for _ in range(15):
        x = t_trunc(x, 13)
    if x != -33:
        caught += 1

    if (not in_family(3, 2, 25)) and orbit(-(3 * 25 - 2), 25, 15)[-1] != -(3 * 25 - 2):
        caught += 1

    if (not in_family(3, 2, 13)) and orbit(-(3 * 13 - 2), 13, 15)[-1] != -(3 * 13 - 2):
        caught += 1

    if (not in_family(3, 4, 15)) and orbit(-(3 * 15 - 4), 15, 15)[-1] != -(3 * 15 - 4):
        caught += 1

    e.check('negative_mutation_controls', caught == total_controls)
    e.emit_ratio('controls', caught, total_controls, sep='/', note='negative-mutation controls caught')

    def t(x, k): return (k * k - 1) * x if x % 2 else x // k
    def loop15(x0, k):
        s = [x0]
        for _ in range(15): s.append(t(s[-1], k))
        return s
    c13 = loop15(-33, 13)
    c15 = loop15(-43, 15)
    assert c13[-1] == -33 and len(set(c13[:-1])) == 15
    assert c15[-1] == -43 and len(set(c15[:-1])) == 15
    e.check('box1_k13', c13[-1] == -33 and len(set(c13[:-1])) == 15)
    e.check('box1_k15', c15[-1] == -43 and len(set(c15[:-1])) == 15)
    print(f'Section 6: controls {caught}/{total_controls}; Box 1 c13[-1]={c13[-1]}, c15[-1]={c15[-1]}')


def main() -> int:
    e = GroupedEmitter()
    check_section1_listed_and_k3(e)
    check_section2_k13_and_k15(e)
    check_section3_symbolic_family(e)
    fam_by_k = check_section4_family_to_1001_and_odd_ranges(e)
    check_section5_sweeps_and_floors(e, fam_by_k)
    check_section6_controls_and_box1(e)
    e.save()
    print('ALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
