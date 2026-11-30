// Independent verifier for odd open chains at the crystal--dimer crossing.
// Build with a C++17 compiler and GMP, then run the executable without arguments.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using U = std::uint64_t;
using Gaps = std::array<U, 6>;
constexpr U D = U{1} << 17;  // reciprocal-gap coordinates on [0,D]
constexpr U A = U{1} << 30;  // fixed-point unit for distances and sums
constexpr U S = U{1} << 14;  // power table has step 1/S
constexpr U DEN = 100000;

mpz_class power(const mpz_class& x, unsigned n) {
    mpz_class result;
    mpz_pow_ui(result.get_mpz_t(), x.get_mpz_t(), n);
    return result;
}

U ceil_div(U numerator, U denominator) {
    return numerator / denominator + (numerator % denominator != 0);
}

struct Tables {
    std::array<U, D + 1> dist_lo{}, dist_hi{};
    std::array<U, S + 1> f{};

    Tables() {
        for (U y = 1; y <= D; ++y) {
            dist_lo[y] = A * D / y;
            dist_hi[y] = ceil_div(A * D, y);
        }
        const mpz_class a5 = power(A, 5), s14 = power(S, 14);
        for (U i = 0; i <= S; ++i) {
            mpz_class ratio = a5 * power(i, 14) / s14;
            mpz_class root;
            mpz_root(root.get_mpz_t(), ratio.get_mpz_t(), 5);
            f[i] = root.get_ui();
        }
    }

    // A lower bound for A*(t/A)^(14/5) by convexity and the previous secant.
    U power_lo(U t) const {
        const U width = A / S, j = t / width, rem = t % width;
        if (j == 0 || rem == 0) return f[j];
        const U slope = f[j] > f[j-1] ? f[j] - f[j-1] - 1 : 0;
        return f[j] + rem * slope / width;
    }
};

struct Cover {
    const Tables& tab;
    const int n;
    const mpz_class left_factor = power(DEN, 14) * power(A, 9);
    U c = 0, accepted = 0;
    unsigned deepest = 0;

    Cover(const Tables& tables, int particles) : tab(tables), n(particles) {
        // c/DEN is an upper bound for (2/n)^(16/25).
        const mpz_class target = power(DEN, 25) * power(2, 16);
        const mpz_class n16 = power(n, 16);
        U lo = 0, hi = DEN;
        while (hi - lo > 1) {
            U mid = (lo + hi) / 2;
            if (power(mid, 25) * n16 >= target) hi = mid;
            else lo = mid;
        }
        c = hi;
    }

    U repulsion_lo(const Gaps& y) const {
        U sum = 0;
        for (int i = 0; i < n-1; ++i) {
            U dist = 0;
            for (int j = i; j < n-1 && y[j]; ++j) {
                dist += tab.dist_hi[y[j]];
                sum += tab.power_lo(A*A/dist);
            }
        }
        return sum;
    }

    std::int64_t attraction_hi(const Gaps& y) const {
        std::int64_t sum = 0;
        for (int i = 0; i < n-1; ++i) {
            U lo = 0, hi = 0;
            for (int j = i; j < n-1 && y[j]; ++j) {
                lo += tab.dist_lo[y[j]];
                hi += tab.dist_hi[y[j]];
                if ((j-i)%2 == 0) sum += static_cast<std::int64_t>(ceil_div(A*A,lo));
                else sum -= static_cast<std::int64_t>(A*A/hi);
            }
        }
        return sum;
    }

    void visit(const Gaps& low, const Gaps& high, unsigned depth) {
        const U rep = repulsion_lo(low);
        const auto attr = attraction_hi(high);
        if (rep > 0 && (attr <= 0 || power(rep, 5) * left_factor >
                                     power(mpz_class(c) * attr, 14))) {
            ++accepted;
            deepest = std::max(deepest, depth);
            return;
        }
        int k = 0;
        for (int i = 1; i < n-1; ++i)
            if (high[i] - low[i] > high[k] - low[k]) k = i;
        if (high[k] - low[k] < 2) throw std::runtime_error("unresolved box");
        const U mid = (high[k] + low[k]) / 2;
        Gaps left_high = high, right_low = low;
        left_high[k] = right_low[k] = mid;
        visit(low, left_high, depth+1);
        visit(right_low, high, depth+1);
    }

    void run() {
        // The shortest gap is 1. Reflection covers its other possible positions.
        for (int fixed = 0; fixed < n/2; ++fixed) {
            Gaps low{}, high{};
            high.fill(D);
            low[fixed] = D;
            visit(low, high, 0);
        }
        std::cout << n << " particles: " << accepted
                  << " accepted boxes, depth " << deepest << std::endl;
    }
};

int main() {
    static_assert(sizeof(unsigned long) >= 8, "requires a 64-bit unsigned long");
    static const Tables tables;
    for (int n : {3, 5, 7}) Cover(tables, n).run();
}
