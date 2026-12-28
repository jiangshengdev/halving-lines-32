// Propose natural-number potentials. None of the computational assertions
// below are proof premises: Lean checks every required price comparison.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using B=int8_t;
using V=vector<B>;
constexpr int page=3628800;
struct Proc{
 int n,bound,d[13]{},f[13]{},cost;
 string dest;
 bool writeFiles;
 int k;
 using E=array<B,3>;
 vector<E> sc;
 vector<B> v;
 bool strict=false;
 Proc(int k_,int price,string path) : cost(price),dest(path),writeFiles(dest!="-"),k(k_){
  f[0]=1;for(int i=1;i<=12;i++)f[i]=f[i-1]*i;
  if(writeFiles)filesystem::create_directories(dest);
 }
 template<int S> void relax(int r,int i){
  int j=d[i-1]-d[i];
  if(j<=0||i>=bound)return;
  int a=r-j*f[n-i]+(j-1)*f[n-i-1];
  assert(a>=0 && a+S<=r);
  if(!strict){
   B *p=&v[r],*q=&v[a];
   int more =i<=3;
   for(int t=0;t<S;t++)p[t]=max<int>(p[t],q[t]+more);
  }else{
   E *p=&sc[r],*q=&sc[a];
   for(int t=0;t<S;t++){
    if(i==2)p[t][1]=max<int>(p[t][1],1+max(q[t][0],q[t][2]));
    else if(i<=3)p[t][2]=max<int>(p[t][2],1+q[t][1]);
    else for(int k=0;k<3;k++)p[t][k]=max(p[t][k],q[t][k]);
   }
  }
 }
 void visit(int r,int j){
  if(j<n-4){
    for(int a=0;a<n-j;a++){d[j]=a;visit(r+a*f[n-j-1],j+1);}
    return;
  }
  for(int i=1;i<j;i++)relax<24>(r,i);
  for(int a=0;a<4;a++){
   d[j]=a;
   int p=r+a*6;
   if(j)relax<6>(p,j);
   for(int b=0;b<3;b++){
    d[j+1]=b;int q=p+b*2;
    relax<2>(q,j+1);
    d[j+2]=0;relax<1>(q,j+2);
    d[j+2]=1;relax<1>(q+1,j+2);relax<1>(q+1,j+3);
   }
  }
 }
 void out(const string& key,const V& a,bool right=false){
  if(!writeFiles)return;
  int len=int(a.size());
  V tmp(min(page,len));
  for(int i=0;i<len;i+=page){
   int sz=min(page,len-i);
   const B *p=&a[i];
   if(right){
    for(int u=0;u<sz;u++)tmp[u]=B(72+cost-a[len-1-i-u]);
    p=tmp.data();
   }
   assert(*min_element(p,p+sz)>=0);
   ofstream file(dest+"/"+key+"_"+to_string(i/page)+".bin",ios::binary);
   file.write((const char*)p,sz);
   if(!file)throw runtime_error("write");
  }
 }
 void run(int w,int b,bool s,const string &name,bool right=false){
  n=w;bound=b;strict=s;d[n-1]=0;
  assert(int(v.size())==f[n] && n>=4);
  if(strict){
   sc.resize(f[n]);
   for(int i=0;i<f[n];i++)sc[i]={v[i],0,0};
  }
  if(b>1)visit(0,0);
  if(strict){
   if(writeFiles)for(int mode=0;mode<3;mode++){
    for(int i=0;i<f[n];i++)v[i]=sc[i][mode];
    out(name+"_"+to_string(mode),v,right);
   }
   for(int i=0;i<f[n];i++)v[i]=max(sc[i][0],sc[i][1]);
  }else if(!name.empty())out(name+"_0",v,right);
 }
 void copyDigits(int N,int last){
  int t=f[N-1];
  assert(int(v.size())==t && last<N);
  v.resize(f[N],0);
  for(int i=1;i<=last;i++)memcpy(v.data()+i*t,v.data(),t);
 }
 // For a weighted row, start at 36-d on each of the d-indexed
 // alternatives. They meet after the second constrained column.
 V side(int a,int x,int y,int u,bool st,bool right,int initial=36){
  int L=12-a;
  int reserve=(x<=L-2 && y<=L-2 ? L-2:L);
  string prefix=right ? "R":"L";
  V merged(f[k-L+1],0);
  for(int i=0;i<=max(0,y-u);i++){
   v.assign(f[k-L],0);v[0]=initial-i;
   for(int c=L;c>=L-1;c--){
    if(c<L)copyDigits(k-c,max(0,reserve-1-c));
    run(k-c,(c==L ? x:min(y,u+i))-c,st,prefix+to_string(c)+"_"+to_string(i),right);
   }
   for(int j=0;j<int(merged.size());j++)merged[j]=max(merged[j],v[j]);
  }
  v=move(merged);
  for(int c=L-2;c>=1;c--){
   copyDigits(k-c,max(0,reserve-1-c));
   run(k-c,k-c,st,prefix+to_string(c)+"_0",right);
  }
  return move(v);
 }
 // One exceptional crossing. The position plus the pending digit
 // names the mode. With c=1 each outstanding digit may be released.
 V single(){
  assert(k==12);
  array<V,13> tab;
  for(auto &p:tab)p.assign(f[7],0);
  tab[0][0]=36;
  for(int c=5;c>=1;c--){
   int N=12-c,t=f[N-1],cap=c==5?9:12;
   if(c<5)for(int d=0;d<=12;d++){
    if(2<=d && d<6){
     tab[d].assign(f[N],0);
     continue;
    }
    v=move(tab[d]);
    copyDigits(N,4-c+(d>=6));
    tab[d]=move(v);
    if(d>=6){
     B *p=tab[1].data()+(d-(c+1))*t;
     for(int j=0;j<t;j++)p[j]=max(p[j],tab[d][j]);
    }
   }
   auto close=[&](int d){
    v=move(tab[d]);
    run(N,cap-c,false,"L"+to_string(c)+"_"+to_string(d));
    tab[d]=move(v);
   };
   close(0);
   for(int j=0;j<N;j++)for(int h=0;h<=min(5-c,j);h++){
    int d=c+j+1;
    if(c>1&&d<=5)d=1;
    B *destp=tab[d].data()+h*t;
    const B *src=tab[0].data()+j*t;
    for(int z=0;z<t;z++)destp[z]=max(destp[z],src[z]);
   }
   for(int d=1;d<=12;d++)if(d==1||c==1||d>=6)close(d);
  }
  V ans(f[k]);
  for(int j=0;j<12;j++){
   B *p=ans.data()+j*f[11];
   if(j<=4)memcpy(p,tab[1].data(),f[11]);
   if(j>0)for(int i=0;i<f[11];i++)p[i]=max(p[i],tab[j+1][i]);
  }
  return ans;
 }
 void solve(int a,int b,int x1,int x2,int y1,int y2,int u,int w,bool st,bool low){
  auto r=side(b,y1,y2,w,st,true);
  if(low)v=single();
  else{
   v=side(a,x1,x2,u,st,false);
   copyDigits(k,(x1<=10-a && x2<=10-a ? 10-a:12-a)-1);
  }
  run(k,k,false,"Center");
  int best=-100;
  for(int i=k-(y1<=10-b && y2<=10-b ? 10-b:12-b);i<k;i++){
   const int s=f[k-1];
   for(int j=0;j<s;j++)best=max(best,v[i*s+j]+r[s-1-j]-72);
  }
  cout<<k<<" "<<a<<" "<<b<<" ["<<x1<<","<<x2<<"] ["<<y1<<","<<y2<<"] "
      <<u<<" "<<w<<" "<<st<<" "<<low<<" "<<best<<" <= "<<cost<<endl;
  if(best>cost)throw runtime_error("invalid potential");
 }
};
// Three direct extra rectangles and one low rectangle share a center.
// All four rows use their own starting credit and release tests.
void shared(string root){
 Proc common(12,0,root+"/T12Center");
 Proc one(12,47,root+"/T12f");
 common.v=one.single();
 vector<V> right;
 right.push_back(one.side(7,9,12,12,false,true));
 int f=common.f[11];
 auto add=[&](const string& key,int x,int y,int z,int w,int t,int cost){
  Proc p(12,cost+t,root+"/"+key);
  V left=p.side(7,x,y,12,false,false,36+t);
  for(int i=0;i<5;i++)for(int j=0;j<f;j++){
   B& a=common.v[i*f+j];
   a=max(a,left[j]);
  }
  right.push_back(p.side(6,z,w,12,false,true));
 };
 add("T12c",7,9,5,8,3,44);
 add("T12d",4,6,9,9,4,43);
 add("T12e",9,9,4,4,2,44);
 common.run(12,12,false,"Center");
 const int release[]={5,6,6,4},offset[]={0,3,4,2},cap[]={47,44,43,44};
 for(int j=0;j<4;j++){
  int best=-100;
  for(int i=12-release[j];i<12;i++)for(int r=0;r<f;r++)
   best=max(best,common.v[i*f+r]+right[j][f-1-r]-72-offset[j]);
  cout<<"shared "<<j<<" credit "<<offset[j]<<" value "<<best<<" <= "<<cap[j]<<endl;
  if(best>cap[j])throw runtime_error("shared potential");
 }
}
#ifndef SIDE_LIBRARY
int main(int argc,char**argv){
 if(argc==3 && string(argv[2])=="shared"){shared(argv[1]);return 0;}
 if(argc!=2)return 2;
 int k,a,b,x1,x2,y1,y2,u,w,st,low,cost;
 while(cin>>k>>a>>b>>x1>>x2>>y1>>y2>>u>>w>>st>>low>>cost)
  Proc(k,cost,argv[1]).solve(a,b,x1,x2,y1,y2,u,w,st,low);
}
#endif
