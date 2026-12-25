// Independent C++17 verifier for Erdős Problem #688 coverings and 1-leaf LP-dual certificates.
// Zero third-party dependencies. Parses data/coverings.json and data/root_certs_q7.json directly
// and checks every covering and integer LP-dual inequality from scratch.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

static bool is_prime(int m) {
    if (m < 2) return false;
    if (m % 2 == 0) return m == 2;
    for (int d = 3; 1LL * d * d <= m; d += 2) {
        if (m % d == 0) return false;
    }
    return true;
}

static std::vector<int> primes_in_range(int q, int n) {
    std::vector<int> out;
    for (int p = q; p <= n; ++p) {
        if (is_prime(p)) out.push_back(p);
    }
    return out;
}

// Minimal recursive-descent JSON parser for exact integers, strings, arrays, objects.
struct JsonVal {
    enum Type { J_NULL, J_INT, J_STR, J_ARR, J_OBJ } type = J_NULL;
    long long iv = 0;
    std::string sv;
    std::vector<JsonVal> av;
    std::map<std::string, JsonVal> ov;
};

struct JsonParser {
    const std::string &s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\n' || s[pos] == '\r' || s[pos] == '\t')) ++pos;
    }

    std::string parse_str() {
        skip_ws();
        if (pos >= s.size() || s[pos] != '"') { std::cerr << "JSON error: expected \"\n"; std::exit(2); }
        ++pos;
        std::string out;
        while (pos < s.size() && s[pos] != '"') {
            if (s[pos] == '\\') { ++pos; if (pos < s.size()) out.push_back(s[pos++]); }
            else out.push_back(s[pos++]);
        }
        if (pos >= s.size()) { std::cerr << "JSON error: unterminated string\n"; std::exit(2); }
        ++pos;
        return out;
    }

    JsonVal parse() {
        skip_ws();
        if (pos >= s.size()) { std::cerr << "JSON error: EOF\n"; std::exit(2); }
        char c = s[pos];
        if (c == '"') {
            JsonVal v; v.type = JsonVal::J_STR; v.sv = parse_str(); return v;
        }
        if (c == '[') {
            ++pos;
            JsonVal v; v.type = JsonVal::J_ARR;
            skip_ws();
            if (pos < s.size() && s[pos] == ']') { ++pos; return v; }
            while (true) {
                v.av.push_back(parse());
                skip_ws();
                if (pos < s.size() && s[pos] == ',') { ++pos; continue; }
                if (pos < s.size() && s[pos] == ']') { ++pos; break; }
                std::cerr << "JSON error: expected , or ]\n"; std::exit(2);
            }
            return v;
        }
        if (c == '{') {
            ++pos;
            JsonVal v; v.type = JsonVal::J_OBJ;
            skip_ws();
            if (pos < s.size() && s[pos] == '}') { ++pos; return v; }
            while (true) {
                std::string k = parse_str();
                skip_ws();
                if (pos >= s.size() || s[pos] != ':') { std::cerr << "JSON error: expected :\n"; std::exit(2); }
                ++pos;
                v.ov[k] = parse();
                skip_ws();
                if (pos < s.size() && s[pos] == ',') { ++pos; continue; }
                if (pos < s.size() && s[pos] == '}') { ++pos; break; }
                std::cerr << "JSON error: expected , or }\n"; std::exit(2);
            }
            return v;
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            size_t start = pos;
            if (s[pos] == '-') ++pos;
            while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') ++pos;
            JsonVal v; v.type = JsonVal::J_INT;
            v.iv = std::stoll(s.substr(start, pos - start));
            return v;
        }
        std::cerr << "JSON error: unexpected char " << c << "\n";
        std::exit(2);
    }
};

static std::string read_file(const std::string &path) {
    std::ifstream in(path);
    if (!in) { std::cerr << "Cannot open " << path << "\n"; std::exit(2); }
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

int main(int argc, char **argv) {
    std::string data_dir = (argc > 1) ? argv[1] : "data";

    std::string cov_text = read_file(data_dir + "/coverings.json");
    JsonVal cov_root = JsonParser{cov_text, 0}.parse();
    const auto &coverings = cov_root.ov.at("coverings").av;

    std::set<int> q5_lb, q7_lb;
    int q7_count = 0;

    for (const auto &entry : coverings) {
        int n = (int)entry.ov.at("n").iv;
        int q = (int)entry.ov.at("q").iv;
        const auto &res_map = entry.ov.at("residues").ov;
        auto ps = primes_in_range(q, n);
        if ((int)res_map.size() != (int)ps.size()) {
            std::cerr << "VIOLATION: prime count mismatch at n=" << n << " q=" << q << "\n";
            return 10;
        }
        std::vector<uint8_t> covered(n + 1, 0);
        for (int p : ps) {
            auto it = res_map.find(std::to_string(p));
            if (it == res_map.end()) {
                std::cerr << "VIOLATION: missing prime " << p << " at n=" << n << " q=" << q << "\n";
                return 10;
            }
            long long r = it->second.iv;
            if (r < 0 || r >= p) {
                std::cerr << "VIOLATION: invalid residue " << r << " mod " << p << "\n";
                return 10;
            }
            for (int x = (r == 0 ? p : (int)r); x <= n; x += p) covered[x] = 1;
        }
        for (int x = 1; x <= n; ++x) {
            if (!covered[x]) {
                std::cerr << "VIOLATION: uncovered element " << x << " at n=" << n << " q=" << q << "\n";
                return 10;
            }
        }
        int max_p = ps.back();
        for (int m = max_p + 1; m <= n; ++m) {
            if (is_prime(m)) {
                std::cerr << "VIOLATION: prime " << m << " above max_p=" << max_p << "\n";
                return 10;
            }
        }
        if (q == 5) {
            for (int m = max_p; m <= n; ++m) q5_lb.insert(m);
        } else if (q == 7) {
            ++q7_count;
            for (int m = max_p; m <= n; ++m) q7_lb.insert(m);
        }
        std::cout << "[C++ OK] covering q=" << q << " n=" << n
                  << " primes=" << ps.size() << " range=[" << max_p << "," << n << "]\n";
    }

    std::string cert_text = read_file(data_dir + "/root_certs_q7.json");
    JsonVal cert_root = JsonParser{cert_text, 0}.parse();
    const auto &certs = cert_root.ov.at("certificates").av;

    std::set<int> q7_unsat;
    for (const auto &cert : certs) {
        int n = (int)cert.ov.at("n").iv;
        int q = (int)cert.ov.at("q").iv;
        long long rec_lhs = cert.ov.at("lhs").iv;
        long long rec_rhs = cert.ov.at("rhs").iv;
        const auto &w_arr = cert.ov.at("weights").av;
        if ((int)w_arr.size() != n) {
            std::cerr << "VIOLATION: weight length mismatch at n=" << n << "\n";
            return 10;
        }
        std::vector<long long> w(n + 1, 0);
        long long rhs = 0;
        for (int x = 1; x <= n; ++x) {
            w[x] = w_arr[x - 1].iv;
            if (w[x] < 0) {
                std::cerr << "VIOLATION: negative weight at n=" << n << " x=" << x << "\n";
                return 10;
            }
            rhs += w[x];
        }
        auto ps = primes_in_range(q, n);
        long long lhs = 0;
        for (int p : ps) {
            long long best = 0;
            for (int r = 0; r < p; ++r) {
                long long s = 0;
                for (int x = (r == 0 ? p : r); x <= n; x += p) s += w[x];
                if (s > best) best = s;
            }
            lhs += best;
        }
        if (lhs >= rhs || lhs != rec_lhs || rhs != rec_rhs) {
            std::cerr << "VIOLATION: dual cert failed at n=" << n << " lhs=" << lhs << " rhs=" << rhs << "\n";
            return 10;
        }
        if (q == 7) q7_unsat.insert(n);
        std::cout << "[C++ OK] 1-leaf dual q=" << q << " n=" << n
                  << " lhs=" << lhs << " < rhs=" << rhs << " (margin=" << (rhs - lhs) << ")\n";
    }

    std::vector<int> exact_L5;
    for (int n : q5_lb) if (q7_unsat.count(n)) exact_L5.push_back(n);
    std::vector<int> expected_L5 = {241, 242, 243, 244, 245, 246, 247};
    if (exact_L5 != expected_L5) {
        std::cerr << "VIOLATION: exact L(n)=5 mismatch\n";
        return 10;
    }

    for (int m : {230, 231, 232}) {
        if (is_prime(m)) {
            std::cerr << "VIOLATION: unexpected prime in 230..232\n";
            return 10;
        }
    }

    std::cout << "CPP_VERDICT: ALL_CHECKS_PASSED"
              << " exact_L5=241..247"
              << " q7_unsat_count=" << q7_unsat.size()
              << " q7_first_n=" << *q7_lb.begin()
              << " q7_proved_ints=" << q7_lb.size()
              << " q7_witnesses=" << q7_count << "\n";
    return 0;
}
