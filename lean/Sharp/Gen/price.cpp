// Untrusted Bellman potential producer. Every inequality is checked by Lean.
// Lehmer digits are updated by an ascending swap at i as (a,b) -> (b+1,a).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using Byte = uint8_t;
struct Price {
    int k;
    int f[14]{}, d[14]{};
    int col = 0;
    bool banned;
    std::vector<Byte> x;
    Price(int n, bool b): k(n), banned(b) {
        if (k < 3 || k > 12) throw std::runtime_error("group size");
        f[0] = 1;
        for (int i=1;i<=k;++i) f[i] = f[i-1]*i;
        x.resize(f[k]);
    }
    static bool forbid(int g, int i) {
        return ((g == 13 || g == 15) && i == 2) || (g == 14 && (i == 2 || i == 4));
    }
    template<int S> inline void accept(int r, int i) {
        int j = d[i] - d[i-1];
        if (j < 0 || (banned && forbid(col+i,i))) return;
        int to = r + (j+1)*f[k-i] - j*f[k-i-1];
        assert(r+S <= to && to+S <= f[k]);
        Byte *dest = x.data()+r;
        const Byte *src = x.data()+to;
        if (col+i == 14) {
            for (int z=0;z<S;z++) dest[z] = std::max<int>(dest[z],src[z]+3+(src[z]&1));
        } else {
            for (int z=0;z<S;z++) dest[z] = std::max(dest[z],src[z]);
        }
    }
    void visit(int r, int j) {
        if (j<k-4) {
            for (int a=k-j-1;a>=0;--a) {
                d[j]=a;
                visit(r+a*f[k-j-1],j+1);
            }
            return;
        }
        for (int i=1;i<j;++i) accept<24>(r,i);
        for (int a=3;a>=0;--a) {
            d[j]=a;
            int p=r+a*6;
            if (j) accept<6>(p,j);
            for (int b=2;b>=0;--b) {
                d[j+1]=b;
                int q=p+2*b;
                accept<2>(q,j+1);
                d[j+2]=1;
                accept<1>(q+1,j+2);
                d[j+2]=0;
                accept<1>(q,j+2);
                accept<1>(q,j+3);
            }
        }
    }
    void pass(int offset) {
        col = offset;
        for (auto& v:x) v &= 254;
        visit(0,0);
    }
    void write(const fs::path& path) const {
        std::ofstream out(path, std::ios::binary);
        out.write(reinterpret_cast<const char*>(x.data()),x.size());
        if (!out) throw std::runtime_error("write");
    }
};

int main(int argc, char **argv) {
    if (argc != 6) throw std::runtime_error("usage: price k a b ban directory");
    int k=std::stoi(argv[1]),a=std::stoi(argv[2]),b=std::stoi(argv[3]);
    if (k<4 || k>12 || a<0 || b<0 || a>17 || b>17) throw std::runtime_error("parameters");
    fs::path base=argv[5];
    fs::create_directories(base);
    Price p(k,std::stoi(argv[4]));
    std::vector<int> columns;
    for (int i=a;i<=17;++i) columns.push_back(i);
    for (int i=17;i>=b;--i) columns.push_back(i);
    for (int j=int(columns.size())-1;j>=0;--j) {
        p.pass(columns[j]);
        p.write(base/(std::to_string(j)+".bin"));
    }
    std::cout<<int(p.x.front()/2)<<std::endl;
}
