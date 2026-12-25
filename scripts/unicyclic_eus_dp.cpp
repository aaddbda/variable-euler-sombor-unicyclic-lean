// Exact DP for Variable Euler-Sombor Index on Chemical Unicyclic Graphs U_{n, g} (Delta <= 4)
// EUS_lam(G) = sum_{uv in E(G)} sqrt(d_u^2 + d_v^2 + lam * d_u * d_v), lam in (-2, 2).
// Exact bottom-up subtree DP + exact cycle DP across all (n, g) with n in [5, maxN], g in [3, maxG].
// Uses std::fabs (no long-double fabs). Compile with: g++ -std=c++17 -O3 -pthread -Wall -Wextra

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>

static const std::array<std::pair<int, int>, 10> PAIRS = {{
    {1, 1}, {1, 2}, {1, 3}, {1, 4}, {2, 2}, {2, 3}, {2, 4}, {3, 3}, {3, 4}, {4, 4}
}};

static inline int pair_idx(int u, int v) {
    if (u > v) std::swap(u, v);
    if (u == 1) return v - 1;
    if (u == 2) return 4 + (v - 2);
    if (u == 3) return 7 + (v - 3);
    return 9;
}

using Vec10 = std::array<uint16_t, 10>;

static inline Vec10 add_vec(const Vec10& a, const Vec10& b) {
    Vec10 c;
    for (int i = 0; i < 10; ++i) c[i] = static_cast<uint16_t>(a[i] + b[i]);
    return c;
}

static inline Vec10 add_edge(Vec10 a, int u, int v) {
    a[pair_idx(u, v)]++;
    return a;
}

static inline std::string vec_to_json(const Vec10& v) {
    std::ostringstream oss;
    oss << "{";
    bool first = true;
    for (int i = 0; i < 10; ++i) {
        if (v[i] == 0) continue;
        if (!first) oss << ", ";
        oss << "\"m" << PAIRS[i].first << PAIRS[i].second << "\": " << v[i];
        first = false;
    }
    oss << "}";
    return oss.str();
}

static inline std::string diff_to_json(const Vec10& a, const Vec10& b) {
    std::ostringstream oss;
    oss << "{";
    bool first = true;
    for (int i = 0; i < 10; ++i) {
        int d = static_cast<int>(a[i]) - static_cast<int>(b[i]);
        if (d == 0) continue;
        if (!first) oss << ", ";
        oss << "\"m" << PAIRS[i].first << PAIRS[i].second << "\": " << d;
        first = false;
    }
    oss << "}";
    return oss.str();
}

struct ValVec {
    double val = 0.0;
    Vec10 vec = {};
    bool ok = false;
};

static inline std::array<double, 10> weights(double lam) {
    std::array<double, 10> w;
    for (int i = 0; i < 10; ++i) {
        double u = PAIRS[i].first;
        double v = PAIRS[i].second;
        w[i] = std::sqrt(u * u + v * v + lam * u * v);
    }
    return w;
}

static inline double eval_vec(const Vec10& v, const std::array<double, 10>& w) {
    double s = 0.0;
    for (int i = 0; i < 10; ++i) s += v[i] * w[i];
    return s;
}

struct ModeResult {
    bool is_max;
    double lam;
    // indexed [g][n]
    std::vector<std::vector<ValVec>> best;
};

static ModeResult solve_one(int maxN, int maxG, double lam, bool is_max) {
    auto w = weights(lam);
    auto better = [is_max](double a, double b) {
        return is_max ? (a > b + 1e-12) : (a < b - 1e-12);
    };
    const int MAXS = maxN - 2; // max tree attached to a single cycle vertex (since g >= 3)
    // sub[s][deg_as_child] where deg_as_child in {1, 2, 3, 4} (1 = leaf, c = deg - 1 children)
    std::vector<std::array<ValVec, 5>> sub(MAXS + 1);
    sub[1][1] = {0.0, {}, true};

    for (int s = 2; s <= MAXS; ++s) {
        // Combine 1, 2, or 3 rooted subtrees summing to s-1
        // dp_c[used_children][sum_size]
        std::vector<std::vector<ValVec>> dp(4, std::vector<ValVec>(s));
        dp[0][0] = {0.0, {}, true};
        for (int c = 1; c <= 3; ++c) {
            for (int tot = c; tot <= s - 1; ++tot) {
                ValVec best;
                for (int p = 1; p <= tot - (c - 1); ++p) {
                    const auto& prev = dp[c - 1][tot - p];
                    if (!prev.ok) continue;
                    for (int dc = 1; dc <= 4; ++dc) {
                        const auto& ch = sub[p][dc];
                        if (!ch.ok) continue;
                        double v = prev.val + ch.val;
                        // Defer parent edge until rdeg = 1 + c is known, so just store sum of child edges
                        // WAIT: edge weight depends on rdeg = 1 + c! So build per target rdeg below!
                        (void)v;
                    }
                }
            }
        }
        // Build per target child count C in {1, 2, 3}, rdeg = 1 + C
        for (int C = 1; C <= 3; ++C) {
            int rdeg = 1 + C;
            std::vector<std::vector<ValVec>> dc_dp(C + 1, std::vector<ValVec>(s));
            dc_dp[0][0] = {0.0, {}, true};
            for (int c = 1; c <= C; ++c) {
                for (int tot = c; tot <= s - 1; ++tot) {
                    ValVec cur;
                    for (int p = 1; p <= tot - (c - 1); ++p) {
                        const auto& prev = dc_dp[c - 1][tot - p];
                        if (!prev.ok) continue;
                        for (int dch = 1; dch <= 4; ++dch) {
                            const auto& ch = sub[p][dch];
                            if (!ch.ok) continue;
                            double nv = prev.val + ch.val + w[pair_idx(rdeg, dch)];
                            if (!cur.ok || better(nv, cur.val)) {
                                cur.ok = true;
                                cur.val = nv;
                                cur.vec = add_edge(add_vec(prev.vec, ch.vec), rdeg, dch);
                            }
                        }
                    }
                    dc_dp[c][tot] = cur;
                }
            }
            sub[s][rdeg] = dc_dp[C][s - 1];
        }
    }

    // cv[s][deg] where deg in {2, 3, 4} (cycle vertex has 2 cycle edges + C = deg - 2 subtrees)
    std::vector<std::array<ValVec, 5>> cv(MAXS + 1);
    cv[1][2] = {0.0, {}, true};
    for (int s = 2; s <= MAXS; ++s) {
        for (int C = 1; C <= 2; ++C) {
            int rdeg = 2 + C;
            std::vector<std::vector<ValVec>> dc_dp(C + 1, std::vector<ValVec>(s));
            dc_dp[0][0] = {0.0, {}, true};
            for (int c = 1; c <= C; ++c) {
                for (int tot = c; tot <= s - 1; ++tot) {
                    ValVec cur;
                    for (int p = 1; p <= tot - (c - 1); ++p) {
                        const auto& prev = dc_dp[c - 1][tot - p];
                        if (!prev.ok) continue;
                        for (int dch = 1; dch <= 4; ++dch) {
                            const auto& ch = sub[p][dch];
                            if (!ch.ok) continue;
                            double nv = prev.val + ch.val + w[pair_idx(rdeg, dch)];
                            if (!cur.ok || better(nv, cur.val)) {
                                cur.ok = true;
                                cur.val = nv;
                                cur.vec = add_edge(add_vec(prev.vec, ch.vec), rdeg, dch);
                            }
                        }
                    }
                    dc_dp[c][tot] = cur;
                }
            }
            cv[s][rdeg] = dc_dp[C][s - 1];
        }
    }

    ModeResult res;
    res.is_max = is_max;
    res.lam = lam;
    res.best.assign(maxG + 1, std::vector<ValVec>(maxN + 1));

    // Cycle DP: fix first vertex degree d0 in {2, 3, 4}
    for (int d0 = 2; d0 <= 4; ++d0) {
        // dp[step][n_used][d_last]
        // step runs 1..maxG
        std::vector<std::vector<std::array<ValVec, 5>>> dp(
            maxG + 1, std::vector<std::array<ValVec, 5>>(maxN + 1));
        for (int s = 1; s <= MAXS && s <= maxN; ++s) {
            if (cv[s][d0].ok) dp[1][s][d0] = cv[s][d0];
        }
        for (int step = 2; step <= maxG; ++step) {
            for (int n0 = step; n0 <= maxN; ++n0) {
                for (int dcur = 2; dcur <= 4; ++dcur) {
                    ValVec best;
                    for (int s = 1; s <= std::min(MAXS, n0 - (step - 1)); ++s) {
                        const auto& c = cv[s][dcur];
                        if (!c.ok) continue;
                        for (int dprev = 2; dprev <= 4; ++dprev) {
                            const auto& prev = dp[step - 1][n0 - s][dprev];
                            if (!prev.ok) continue;
                            double nv = prev.val + c.val + w[pair_idx(dprev, dcur)];
                            if (!best.ok || better(nv, best.val)) {
                                best.ok = true;
                                best.val = nv;
                                best.vec = add_edge(add_vec(prev.vec, c.vec), dprev, dcur);
                            }
                        }
                    }
                    dp[step][n0][dcur] = best;
                }
            }
            // Close cycle at girth g = step (for step >= 3)
            if (step >= 3) {
                for (int n0 = step; n0 <= maxN; ++n0) {
                    for (int dlast = 2; dlast <= 4; ++dlast) {
                        const auto& st = dp[step][n0][dlast];
                        if (!st.ok) continue;
                        double fv = st.val + w[pair_idx(dlast, d0)];
                        auto& out = res.best[step][n0];
                        if (!out.ok || better(fv, out.val)) {
                            out.ok = true;
                            out.val = fv;
                            out.vec = add_edge(st.vec, dlast, d0);
                        }
                    }
                }
            }
        }
    }
    return res;
}

int main(int argc, char** argv) {
    int maxN = (argc >= 2) ? std::stoi(argv[1]) : 30;
    int maxG = (argc >= 3) ? std::stoi(argv[2]) : 10;
    std::string out_json = (argc >= 4) ? argv[3] : "unicyclic_eus_dp_results.json";

    // Build dense lambda grid on (-2, 2)
    std::vector<double> lams;
    std::vector<double> specials = {
        -1.999, -1.995, -1.99, -1.98, -1.97, -1.96, -1.95, -1.9, -1.85, -1.8, -1.75,
        -1.7, -1.69, -1.65, -1.6, -1.55, -1.5, -1.47, -1.46, -1.45, -1.4, -1.3, -1.2,
        -1.1, -1.05, -1.01, -1.001, -1.0, -0.999, -0.99, -0.95, -0.9, -0.8, -0.7,
        -0.6, -0.5, -0.4, -0.3, -0.2, -0.1, 0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7,
        0.8, 0.9, 1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 1.95, 1.99
    };
    for (double x : specials) lams.push_back(x);
    for (int i = 0; i <= 40; ++i) {
        double x = -1.99 + i * (3.98 / 40.0);
        lams.push_back(std::round(x * 1000.0) / 1000.0);
    }
    std::sort(lams.begin(), lams.end());
    lams.erase(std::unique(lams.begin(), lams.end(),
               [](double a, double b) { return std::abs(a - b) < 1e-9; }), lams.end());

    // Reference at lam = 1.0
    ModeResult refMax = solve_one(maxN, maxG, 1.0, true);
    ModeResult refMin = solve_one(maxN, maxG, 1.0, false);

    std::vector<ModeResult> resMax(lams.size()), resMin(lams.size());
    std::vector<std::thread> ths;
    const int nthreads = 24;
    auto worker = [&](int tid) {
        for (size_t i = tid; i < lams.size(); i += nthreads) {
            resMax[i] = solve_one(maxN, maxG, lams[i], true);
            resMin[i] = solve_one(maxN, maxG, lams[i], false);
        }
    };
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    // Collect flips vs lam = 1.0
    int max_flips = 0, min_flips = 0;
    int max_pos_flips = 0, min_pos_flips = 0;
    std::ofstream ofs(out_json);
    ofs << "{\n";
    ofs << "  \"maxN\": " << maxN << ",\n";
    ofs << "  \"maxG\": " << maxG << ",\n";
    ofs << "  \"num_lambdas\": " << lams.size() << ",\n";

    // Store unique flip deltas and all flipping (mode, n, g)
    struct FlipRec {
        std::string mode;
        int n, g;
        double highest_flip_lam;
        double max_gap_lam;
        double max_gap;
        Vec10 ref_vec, flip_vec;
    };
    std::vector<FlipRec> flips;
    std::map<std::string, int> unique_deltas_max, unique_deltas_min;

    auto scan_mode = [&](const std::string& mode, bool is_max,
                         const ModeResult& ref, const std::vector<ModeResult>& all) {
        for (int g = 3; g <= maxG; ++g) {
            for (int n = g; n <= maxN; ++n) {
                const auto& r = ref.best[g][n];
                if (!r.ok) continue;
                bool flipped = false;
                double high_lam = -3.0, best_gap = 0.0, best_lam = 0.0;
                Vec10 best_v = {};
                for (size_t i = 0; i < lams.size(); ++i) {
                    const auto& c = all[i].best[g][n];
                    if (!c.ok) continue;
                    auto w = weights(lams[i]);
                    double rv = eval_vec(r.vec, w);
                    double gap = is_max ? (c.val - rv) : (rv - c.val);
                    if (gap > 1e-7) {
                        flipped = true;
                        if (lams[i] > high_lam) high_lam = lams[i];
                        if (lams[i] >= 0.0) {
                            if (is_max) ++max_pos_flips;
                            else ++min_pos_flips;
                        }
                        if (gap > best_gap) {
                            best_gap = gap;
                            best_lam = lams[i];
                            best_v = c.vec;
                        }
                    }
                }
                if (flipped) {
                    if (is_max) ++max_flips;
                    else ++min_flips;
                    // Record flip at highest flipping lambda (most informative for threshold!)
                    Vec10 hi_v = best_v;
                    for (size_t i = 0; i < lams.size(); ++i) {
                        if (std::abs(lams[i] - high_lam) < 1e-9) {
                            hi_v = all[i].best[g][n].vec;
                            break;
                        }
                    }
                    flips.push_back({mode, n, g, high_lam, best_lam, best_gap, r.vec, hi_v});
                    std::string dj = diff_to_json(hi_v, r.vec);
                    if (is_max) unique_deltas_max[dj]++;
                    else unique_deltas_min[dj]++;
                }
            }
        }
    };
    scan_mode("MAX", true, refMax, resMax);
    scan_mode("MIN", false, refMin, resMin);

    // Also count total (n, g, lam) evaluations
    long long ng_count = 0;
    for (int g = 3; g <= maxG; ++g)
        for (int n = g; n <= maxN; ++n)
            if (refMax.best[g][n].ok) ++ng_count;
    long long total_evals = ng_count * static_cast<long long>(lams.size()) * 2;

    ofs << "  \"ng_pairs\": " << ng_count << ",\n";
    ofs << "  \"total_evals\": " << total_evals << ",\n";
    ofs << "  \"max_flips\": " << max_flips << ",\n";
    ofs << "  \"min_flips\": " << min_flips << ",\n";
    ofs << "  \"max_pos_flips_ge0\": " << max_pos_flips << ",\n";
    ofs << "  \"min_pos_flips_ge0\": " << min_pos_flips << ",\n";
    ofs << "  \"unique_max_deltas\": {\n";
    {
        size_t idx = 0;
        for (const auto& kv : unique_deltas_max) {
            ++idx;
            ofs << "    \"" << (idx - 1) << "\": {\"count\": " << kv.second
                << ", \"delta\": " << kv.first << "}"
                << (idx < unique_deltas_max.size() ? "," : "") << "\n";
        }
    }
    ofs << "  },\n";
    ofs << "  \"flips\": [\n";
    for (size_t i = 0; i < flips.size(); ++i) {
        const auto& fr = flips[i];
        ofs << "    {\"mode\": \"" << fr.mode << "\", \"n\": " << fr.n << ", \"g\": " << fr.g
            << ", \"highest_flip_lam\": " << std::fixed << std::setprecision(4) << fr.highest_flip_lam
            << ", \"max_gap_lam\": " << fr.max_gap_lam
            << ", \"max_gap\": " << std::setprecision(10) << fr.max_gap
            << ", \"ref_vec\": " << vec_to_json(fr.ref_vec)
            << ", \"flip_vec\": " << vec_to_json(fr.flip_vec)
            << ", \"delta\": " << diff_to_json(fr.flip_vec, fr.ref_vec)
            << "}" << (i + 1 < flips.size() ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";

    std::cout << "[UNICYCLIC EUS DP] maxN=" << maxN << " maxG=" << maxG
              << " lambdas=" << lams.size() << " ng_pairs=" << ng_count
              << " total_evals=" << total_evals << "\n";
    std::cout << "  MAX flips=" << max_flips << " (lam>=0: " << max_pos_flips
              << ") | unique_deltas=" << unique_deltas_max.size() << "\n";
    std::cout << "  MIN flips=" << min_flips << " (lam>=0: " << min_pos_flips << ")\n";
    for (const auto& kv : unique_deltas_max) {
        std::cout << "  [MAX delta x" << kv.second << "] " << kv.first << "\n";
    }
    return 0;
}
