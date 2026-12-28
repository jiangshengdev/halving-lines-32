// Untrusted suffix estimator for H32.Chip26. All supplied numbers are
// challenged by the Lean checker, including unused and end states.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Byte=uint8_t;
using Page=vector<Byte>;
namespace fs=std::filesystem;

struct Graph {
    int k,n=1;
    vector<array<int,9>> up;
    explicit Graph(int k) : k(k) {
        assert(k==8 || k==9);
        vector<int> perm;
        for(int i=0;i<k;i++){perm.push_back(i);n*=i+1;}
        up.resize(n);
        auto rank=[&](){
            int r=0;
            for(int i=0;i<k;i++){
                r*=k-i;
                for(int j=i+1;j<k;j++)r+=perm[j]<perm[i];
            }
            return r;
        };
        int r=0;
        do{
            assert(rank()==r);
            for(int i=1;i<k;i++)if(perm[i-1]<perm[i]){
                swap(perm[i-1],perm[i]);
                up[r][i]=rank();
                swap(perm[i-1],perm[i]);
                assert(up[r][i]>r);
            }
            r++;
        }while(next_permutation(perm.begin(),perm.end()));
        assert(r==n);
    }
    void solve(const fs::path& path,int a,int b,int s,int r,int t,int u) const {
        fs::create_directories(path);
        vector<Page> next(1,Page(n,0));
        for(int c=31-b;c>=a;c--){
            bool second=c>15;
            int last=second?u:r;
            int shift=second?31-c:c;
            vector<Page> now(last+1,Page(n,0));
            for(int j=last;j>=0;j--){
                auto& p=now[j];
                const auto& q=next[(c==15 || c==31-b)?0:j];
                int paid=13+((j+(second?t:s))%2)-shift;
                for(int x=n-1;x>=0;x--){
                    int z=q[x]&126;
                    if(j<last)z=max(z,now[j+1][x]&126);
                    for(int i=1;i<k;i++){
                        int y=up[x][i];
                        if(!y)continue;
                        int v=p[y];
                        if(i==paid)v+=3+(v&1);
                        z=max(z,v);
                    }
                    assert(z<124);
                    p[x]=Byte(z);
                }
                ofstream out(path/(to_string(c)+"_"+to_string(j)+".bin"),ios::binary);
                out.write(reinterpret_cast<const char*>(p.data()),n);
                if(!out)throw runtime_error("write");
            }
            next=move(now);
        }
        cout<<path.filename()<<" "<<int(next[0][0])/2<<endl;
    }
};
int main(int argc,char** argv){
    assert(argc==2);
    Graph g8(8),g9(9);
    string name;
    int k,a,b,s,r,t,u;
    while(cin>>name>>k>>a>>b>>s>>r>>t>>u)
        (k==8?g8:g9).solve(fs::path(argv[1])/name,a,b,s,r,t,u);
}
