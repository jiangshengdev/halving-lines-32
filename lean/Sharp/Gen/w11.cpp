// Proposed suffix prices for the two W11 cases. The Lean checker accepts
// arbitrary bytes and checks every required transition on retained digits.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace fs = std::filesystem;

class W11 {
    const int L;
    int place[12]{}, digits[12]{};
    std::vector<uint8_t> table;
    void update(int r, int s, int i, int goal) {
        assert(r < s && s < static_cast<int>(table.size()));
        int p = table[s];
        if (i == goal) p += 3+(p&1);
        if (p >= 128) throw std::runtime_error("price overflow");
        table[r] = std::max<int>(p,table[r]);
    }
    void visit(int r, int depth, int goal) {
        if (depth < L) {
            for (int z=10-depth;z>=0;--z) {
                digits[depth] = z;
                visit(r+z*place[depth+1],depth+1,goal);
            }
            return;
        }
        for (int i=1;i<L;++i) {
            int gap = digits[i]-digits[i-1];
            if (gap >= 0) {
                const int to = r+place[i+1]*(11-i+(10-i)*gap);
                update(r,to,i,goal);
            }
        }
        // A boundary ascent raises the last retained digit by at least one.
        // Every such increase factors into these unit moves.
        if (digits[L-1] < 11-L) update(r,r+1,L,goal);
    }
    void column(int id, int shift, const fs::path& out) {
        if (shift >= 14) return; // monotonicity of the next priced column suffices
        int goal = 14-shift;
        if (!(0 < goal && goal < L)) throw std::runtime_error("goal range");
        for (auto& p:table) p &= 254;
        visit(0,0,goal);
        const int width = int(table.size())/11;
        for (int j=0;j<11;++j) {
            auto name = std::to_string(id)+"."+std::to_string(j)+".dat";
            std::ofstream f(out/name,std::ios::binary);
            f.write(reinterpret_cast<const char*>(table.data()+j*width),width);
            if (!f) throw std::runtime_error("write");
        }
    }
public:
    explicit W11(int cut) : L(11-cut) {
        if (cut != 2 && cut != 3) throw std::runtime_error("bad cut");
        place[L]=1;
        for (int i=L;i>0;--i) place[i-1]=(12-i)*place[i];
        table.resize(place[0]);
    }
    int run(int a, int b, const fs::path& out) {
        fs::create_directories(out);
        std::vector<int> shifts;
        for (int j=a;j<=17;++j) shifts.push_back(j);
        for (int j=17;j>=b;--j) shifts.push_back(j);
        for (int j=int(shifts.size())-1;j>=0;--j) column(j,shifts[j],out);
        return table[0]/2;
    }
};

int main(int argc,char** argv) {
    if (argc != 3) throw std::runtime_error("usage: w11 left|mid DIR");
    std::string kind=argv[1];
    if (kind != "left" && kind != "mid") throw std::runtime_error("case");
    int val = kind=="left" ? W11(3).run(9,7,argv[2]) : W11(2).run(8,8,argv[2]);
    std::cout<<"proposed W11 "<<kind<<" "<<val<<std::endl;
    return val>43 ? 1 : 0;
}
