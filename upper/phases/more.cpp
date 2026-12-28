// Additional two-face suffix proposals. Each Lean page is checked independently.
// This variant uses Lehmer digits directly, without storing the graph.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
namespace fs=std::filesystem;
using namespace std;
using Byte=uint8_t;
using Page=vector<Byte>;
struct Graph {
    int k,f[11]{},d[11]{};
    explicit Graph(int n): k(n) {
        if(k!=8 && k!=10)throw runtime_error("group size");
        f[0]=1;
        for(int i=1;i<=k;i++)f[i]=i*f[i-1];
    }
    void fill(Page& p,int paid) {
        for(int r=f[k]-1;r>=0;r--){
            int bound=p[r]&126;
            for(int i=0;i<k;i++)d[i]=r/f[k-i-1]%(k-i);
            for(int i=1;i<k;i++){
                int delta=d[i]-d[i-1];
                if(delta<0)continue;
                int y=r+(delta+1)*f[k-i]-delta*f[k-i-1];
                assert(y>r&&y<f[k]);
                int price=p[y];
                if(i==paid)price+=3+(price&1);
                bound=max(bound,price);
            }
            assert(bound<124);
            p[r]=Byte(bound);
        }
    }
    void solve(const fs::path& path,int a,int b,int s,int r,int t,int u) {
        fs::create_directories(path);
        vector<Page> next(1,Page(f[k],0));
        for(int c=31-b;c>=a;c--){
            bool second=c>15;
            int last=second?u:r;
            int shift=second?31-c:c;
            vector<Page> now(last+1);
            for(int j=last;j>=0;j--){
                auto& p=now[j];
                p=next[(c==15||c==31-b)?0:j];
                if(j<last)for(int x=0;x<f[k];x++)p[x]=max(p[x],now[j+1][x]);
                fill(p,13+((j+(second?t:s))%2)-shift);
                ofstream out(path/(to_string(c)+"_"+to_string(j)+".bin"),ios::binary);
                out.write(reinterpret_cast<const char*>(p.data()),f[k]);
                if(!out)throw runtime_error("price output");
            }
            next=move(now);
        }
        cout<<path.filename()<<" "<<int(next.front().front())/2<<endl;
    }
};
int main(int argc,char** argv){
    assert(argc==2);
    string name;
    int k,a,b,s,r,t,u;
    while(cin>>name>>k>>a>>b>>s>>r>>t>>u)
        Graph(k).solve(fs::path(argv[1])/name,a,b,s,r,t,u);
}
