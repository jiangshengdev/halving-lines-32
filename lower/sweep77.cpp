// Independent exact certificate via the allowable sequence. Reject parallel
// ties sharing an endpoint and require one adjacent exchange per unordered pair.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=__int128_t;
struct Point{long long x,y;};
struct Event{I dx,dy;int a,b;};
int main(){
 constexpr int N=32;
 array<Point,N> p;
 for (auto &[x,y]:p) if(!(cin>>x>>y)||x < -1000000000000LL||x > 1000000000000LL||y < -1000000000000LL||y > 1000000000000LL)return 1;
 for (auto &[x,y]:p) x-=y; // unimodular shear with distinct first coordinates
 cin>>ws;if(!cin.eof())return 1;
 array<int,N> rank;
 vector<Event> s;
 for(int i=0;i<N;i++){
    rank[i]=0;
    for(int j=0;j<N;j++)if(i!=j){
      if(p[i].x==p[j].x)return 2;
      if(p[i].x<p[j].x) s.push_back({p[j].x-p[i].x,p[j].y-p[i].y,i,j});
      else rank[i]++;
    }
 }
 const auto start=rank;
 auto lt=[](const Event &u,const Event &v){return u.dy*v.dx<v.dy*u.dx;};
 sort(s.begin(),s.end(),lt);
 int count=0,k=0,nd=0;
 for(size_t t=0;t<s.size();){
    size_t end=t;
    array<bool,N> seen{};
    nd++;
    while(end<s.size()&&!lt(s[t],s[end])){
      auto [dx,dy,a,b]=s[end++];
      if(seen[a]||seen[b])return 3;
      seen[a]=seen[b]=true;
      if(rank[b]!=rank[a]+1)return 4;
      if(rank[b]==16)count++;
      swap(rank[a],rank[b]);
      k++;
    }
    t=end;
 }
 for(int i=0;i<N;i++) if(rank[i]!=31-start[i])return 5;
 cout<<"complete reversal, "<<k<<" swaps, "<<nd<<" directions, gate 16 count "<<count<<'\n';
 return k==496 && count==77 ? 0:6;
}
