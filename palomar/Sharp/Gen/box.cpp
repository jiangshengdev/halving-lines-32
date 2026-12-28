// Untrusted suffix potentials for BoxTables. The complete column constraints
// and every byte inequality are checked in Lean. Traversal adapted from price.cpp.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using Byte = uint8_t;
struct Suffix {
    int k, f[11]{}, d[11]{}, col = 0, mask = 0;
    std::vector<Byte> cold, hot;
    explicit Suffix(int n): k(n) {
        if (k < 4 || k > 10) throw std::runtime_error("group size");
        f[0] = 1;
        for (int i=1;i<=k;++i) f[i] = f[i-1]*i;
        cold.resize(f[k]);
        cold.back()=32;
        hot=cold;
    }
    template<int S> inline void accept(int r, int i) {
        int j = d[i] - d[i-1];
        if (j < 0 || ((mask >> i) & 1)==0) return;
        int to = r + (j+1)*f[k-i] - j*f[k-i-1];
        assert(r+S <= to && to+S <= f[k]);
        auto *x = cold.data(), *y = hot.data();
        if (col+i == 12) {
            for (int z=0;z<S;z++) y[r+z] = std::max(y[r+z],x[to+z]);
        } else {
            int pay = col+i >= 13 && col+i <= 15;
            for (int z=0;z<S;z++) {
                x[r+z] = std::max<int>(x[r+z],x[to+z]+pay);
                y[r+z] = std::max<int>(y[r+z],y[to+z]+pay);
            }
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
    void pass(int offset, int slots) {
        col = offset;
        mask = slots;
        visit(0,0);
    }
    void write(const fs::path& path) const {
        std::ofstream out(path, std::ios::binary);
        out.write(reinterpret_cast<const char*>(cold.data()),cold.size());
        out.write(reinterpret_cast<const char*>(hot.data()),hot.size());
        if (!out) throw std::runtime_error("write");
    }
};

int main(int argc, char **argv) {
    if (argc < 3 || argc%2 == 0) throw std::runtime_error("usage: box k directory [shift mask] ...");
    Suffix table(std::stoi(argv[1]));
    fs::path base=argv[2];
    fs::create_directories(base);
    table.write(base/(std::to_string((argc-3)/2)+".bin"));
    for (int j=(argc-3)/2-1; j>=0; --j) {
        table.pass(std::stoi(argv[3+2*j]), std::stoi(argv[4+2*j]));
        table.write(base/(std::to_string(j)+".bin"));
    }
    std::cout<<int(table.cold.front())-32<<" "<<int(table.hot.front())-32<<std::endl;
}
