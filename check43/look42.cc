// Lower-bound search for 42 unit squares in a square of side SIDE/10^6. See ../README.md.
//
// This is check43.cc with another choice of splits: LOOK=20 tries the 20 widest
// splits and takes the one whose two halves shrink most. The rules that remove placements are the same.
// It also has a limit on processor time (CPU), a deeper stack, and a rule for side 7 (RANK) that is off here.
//
// Adapted from s31_chords_dec20/check.cc by Joost de Winter (MIT, see ../LICENSE.de-Winter),
// https://github.com/JoostdeWinter/square-packing at commit 8ae6f7c, which builds on ideas
// of wlo2 (marks and vacancies, chord bands), Mira Cult (arc-pair rule) and Wolfram Bentz
// (marks). The interval calculation in the RANK rule is adapted from rankcut.h by de Winter (s30_proof).
//
// Build: g++ -O3 -march=native -std=c++20 -DBINS=128 -DSIDE=6950000 look42.cc -o look42
// Run:   VAC=3 LOOK=20 ./look42 CASE 5 11 9999999 3733 65 6000     with CASE from 0 to 3610
#include <algorithm>
#include <array>
#if defined(__linux__)
#include <sys/resource.h>
#endif
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
#include <stdexcept>
#include <numeric>
#include <memory>
#include <iomanip>
#include <sstream>
#include <set>
#include <utility>
using namespace std;
using ll=long long;
using bits=uint64_t;
using wide=__int128;
#ifndef SIDE
#error "define SIDE, the container side times 10^6"
#endif
constexpr int M=7,U=SIDE,D=1000000,N=45;
#ifndef BINS
#define BINS 64
#endif
static double LOSS=4.0;
constexpr int B=BINS,R=4*B;
static_assert(B==64||B==128);
// A set of angle bins, one bit per bin. Sets of marks always fit in one word (bits).
using binset=conditional_t<B==64,uint64_t,unsigned __int128>;
constexpr binset bin(int k){return binset(1)<<k;}
inline int lowest(binset b){uint64_t w=uint64_t(b);return w?__builtin_ctzll(w):64+__builtin_ctzll(uint64_t(b>>(B/2)>>(64-B/2)));}
inline int size(binset b){return __builtin_popcountll(uint64_t(b))+__builtin_popcountll(uint64_t(b>>(B/2)>>(64-B/2)))*(B>64);}
// Seven disjoint closed chords of length at least 1 must not fit in a segment of length U.
// The marks move by (7-U)/2, which must be an integer.
static_assert(U<=M*D&&U%2==0);
constexpr ll INF=1LL<<56;
#define each(j,b) for(bits loop_##j=(b),j;loop_##j&&((j=__builtin_ctzll(loop_##j)),true);loop_##j&=loop_##j-1)
#define eachbin(j,b) for(binset loop_##j=(b);loop_##j;loop_##j&=loop_##j-1)if(int j=lowest(loop_##j);true)
constexpr bits bit(int i){return bits(1)<<i;}
struct Pt{int x,y; bool operator<(Pt b)const{return x==b.x?y<b.y:x<b.x;} bool operator==(Pt b)const{return x==b.x&&y==b.y;}};
ll det(Pt a,Pt b){return ll(a.x)*b.y-ll(a.y)*b.x;}
Pt operator-(Pt a,Pt b){return {a.x-b.x,a.y-b.y};}
ll dot(Pt a,Pt b){return ll(a.x)*b.x+ll(a.y)*b.y;}
using Poly=vector<Pt>;
struct HP{Pt a;ll c;};
struct Box{int x0,x1,y0,y1;};
Box bbox(const Poly&p){
 int l=U+1,r=-1,b=U+1,t=-1;
 for(Pt v:p){l=min(l,v.x);r=max(r,v.x);b=min(b,v.y);t=max(t,v.y);}
 return {l,r,b,t};
}
void hull(Poly& p,Poly& q){
 sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());
 if(q.size()<3){p.assign(q.begin(),q.end());return;}
 p.clear();
 auto put=[&](Pt x,int at){int n=p.size();while(n>at&&det(p[n-1]-p[n-2],x-p[n-1])<=0)--n;
 p.resize(n);p.push_back(x);};
 for(Pt v:q)put(v,1);
 int s=p.size();
 for(int j=int(q.size())-2;j>=0;j--)put(q[j],s);
 p.pop_back();
}
Poly tmp;
void crossing(Pt a,Pt b,ll u,ll v){
 // Outward enclosure of the crossing a + u/v (b-a).
 auto part=[&](int x,int y){
  wide num=wide(y-x)*u;
  int off=int(num/v); ll rem=ll(num%v);
  return pair<int,int>{x+off-(rem<0),x+off+(rem>0)};
 };
 auto [x,X]=part(a.x,b.x);auto [y,Y]=part(a.y,b.y);
 tmp.push_back({x,y});if(x<X)tmp.push_back({X,y});
 if(y<Y){tmp.push_back({x,Y});if(x<X)tmp.push_back({X,Y});}
}
bool crop(Poly&p,int a,int val) {
 auto f=[&](Pt x){int c=(a&2)?x.y:x.x; return (a&1)?val-c:c-val;};
 if(p.empty()||none_of(p.begin(),p.end(),[&](Pt x){return f(x)>0;}))return false;
 tmp.clear();Pt z=p.back();int v=f(z);
 for(Pt q:p){
  int w=f(q);if(w<=0)tmp.push_back(q);
  if(w>0&&v<0)crossing(q,z,w,w-v);
  if(w<0&&v>0)crossing(z,q,v,v-w);
  v=w;z=q;
 }
 hull(p,tmp);return true;
}
Pt norm[R],mark[N];alignas(64) ll nx[R],ny[R];int h[B],radiusMin[B];
ll lam[B][R],mid[B][2];
bits nearBy[N];
struct Frame{Pt v;int den;};
Frame frame(int k,int g){return {{g*g-k*k,2*k*g},g*g+k*k};}
// Exact supports and chord depths. All divisions here have nonnegative numerators.
void geom(){
 for(int i=0;i<B;i++){
  auto [z,d]=frame(i,B);
  for(int j=i;j<R;j+=B){norm[j]=z;nx[j]=z.x;ny[j]=z.y;z={-z.y,z.x};}
 }
 for(int k=0;k<B;k++){
  auto m=frame(2*k+1,2*B);
  auto l=frame(k,B),r=frame(k+1,B);
  auto depth=[](Frame a){ll w=a.v.x+a.v.y,b=a.den;return int((b*b+w*b-w*w)*D/(2*b*b));};
  h[k]=min(depth(l),depth(r));
  if((B+k)*(B+k)<=2*B*B&&(B+k+1)*(B+k+1)>=2*B*B)h[k]=207106;
  for(int d=0;d<R;d++){
   auto support=[&](Frame a){return (D/2)*(abs(dot(a.v,norm[d]))+abs(det(a.v,norm[d])))/a.den;};
   lam[k][d]=min(support(l),support(r));
  }
  radiusMin[k]=lam[k][0]/(B*B);
  for(int j=0;j<2;j++)mid[k][j]=dot(m.v,norm[k+j])*(D/2)/m.den;
 }
}
struct Tile{
 binset live=0;
 array<Poly,B> p;
 Box bounds[B],total;
 int l[2],r[2];
 void refresh(){
  live=0;total={U+1,-1,U+1,-1};
  l[0]=l[1]=-U;r[0]=r[1]=2*U;
  for(int k=0;k<B;k++)if(!p[k].empty()){
   live|=bin(k);auto q=bounds[k]=bbox(p[k]);
   total.x0=min(total.x0,q.x0);total.x1=max(total.x1,q.x1);
   total.y0=min(total.y0,q.y0);total.y1=max(total.y1,q.y1);
   l[0]=max(l[0],q.x1-h[k]);r[0]=min(r[0],q.x0+h[k]);
   l[1]=max(l[1],q.y1-h[k]);r[1]=min(r[1],q.y0+h[k]);
  }
 }
};
using State=array<Tile*,N>;
Tile initial[N];

void init();
ll sources=0,updates=0,pairsN=0,changes=0,shavings=0,bands=0,emptyN=0,nodes=0,failed=0,leaves=0;
// Forbidden region is the OPEN intersection dot(a,p) < c.
// Vertices on the boundary survive. For a crossing edge use its first exit.
struct Ban{
 HP f[R];int n;ll lim[4];
 bool possible(Box t)const{
  return ll(t.x0)*B*B<lim[0]&&ll(-t.x1)*B*B<lim[2]&&ll(t.y0)*B*B<lim[1]&&ll(-t.y1)*B*B<lim[3];
 }
 bool remove(const Poly&p,Poly &out)const{
  int cnt=p.size();if(cnt>2048)throw runtime_error("polygon limit");
  bool bad[2048];int ng=0;const HP *last=f;
  for(int i=0;i<cnt;i++){
   bool b=true;auto v=p[i];
   if(dot(last->a,v)>=last->c)b=false;
   else for(int j=0;j<n;j++)if(dot(f[j].a,v)>=f[j].c){last=f+j;b=false;break;}
   bad[i]=b;ng+=b;
  }
  if(!ng)return false;
  if(ng==cnt){out.clear();return true;}
  tmp.clear();
  for(int j=cnt-1,i=0;i<cnt;j=i++){
   if(!bad[i])tmp.push_back(p[i]);
   if(bad[i]!=bad[j]){
    Pt a=p[i],b=p[j];if(bad[j])swap(a,b);
    ll u=1,v=1;
    for(int q=0;q<n;q++){
     auto e=f[q];ll w=dot(e.a,b)-e.c;if(w<=0)continue;
     ll z=e.c-dot(e.a,a);
     if(wide(z)*v<wide(u)*(w+z)){u=z;v=w+z;}
    }
    if(u<v)crossing(a,b,u,v);
   }
  }
  hull(out,tmp);return true;
 }
};

int rowY[7]={902000,1768000,2634000,3500000,4366000,5232000,6098000};
void init(){
 geom();int q=0;
 for(int r=0;r<7;r++)for(int i=0;i<6+r%2;i++)mark[q++]={(r%2?500000+1000000*i:1000000*(i+1))-(7000000-U)/2,rowY[r]-(7000000-U)/2};
 if(q!=N)throw runtime_error("marks");
 static Poly out;
 for(int i=0;i<N;i++){
  Tile&t=initial[i];Pt m=mark[i];
  for(int k=0;k<B;k++){
   // walls and the box |p-m|_inf <= 1/sqrt2
   int a=radiusMin[k],e=707107;
   int x0=max(a,m.x-e),x1=min(U-a,m.x+e),y0=max(a,m.y-e),y1=min(U-a,m.y+e);
   auto&p=t.p[k];p.clear();if(x0>x1||y0>y1)continue;
   p={{x0,y0},{x1,y0},{x1,y1},{x0,y1}};
   Frame F[2]={frame(k,B),frame(k+1,B)};
   auto rot=[](Pt v,int n){while(n--)v={-v.y,v.x};return v;};
   vector<Ban> rules;
   // own mark: for each side normal, n.(p-m)<=D/2*den at the true angle, a positive
   // combination of the two endpoint inequalities, so one endpoint must hold.
   for(int n=0;n<4;n++){Ban b;b.n=0;
    for(int s:{0,1}){Pt v=rot(F[s].v,n);v={-v.x,-v.y};b.f[b.n++]={v,dot(v,m)-ll(D/2)*F[s].den};}
    rules.push_back(b);}
   // nearest-mark rule: six alternatives (forbidden set = all six fail)
   for(int j=0;j<N;j++)if(j!=i){Pt z=mark[j],d=z-m;if(dot(d,d)>ll(2000000)*2000000)continue;
    for(int n=0;n<4;n++){bool ok=true;Ban b;b.n=0;
     for(int s:{0,1}){Pt v=rot(F[s].v,n);if(dot(v,d)<=0){ok=false;break;}
      for(int o=1;o<4;o++){Pt w=rot(F[s].v,n+o);
       // alternative (v-w).p <= v.m-w.z ; fail: (w-v).p < w.z-v.m
       b.f[b.n++]={w-v,dot(w,z)-dot(v,m)};}}
     if(ok)rules.push_back(b);}}
   for(int it=0;it<4;it++){bool ch=false;
    for(auto&b:rules){if(p.empty())break;if(b.remove(p,out)&&out!=p){p.swap(out);ch=true;}}
    if(!ch||p.empty())break;}
  }
  t.refresh();
 }
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){
  auto d=mark[i]-mark[j]; if(dot(d,d)<=ll(2350000)*2350000)nearBy[i]|=bit(j);
 }
}
// R4. A and T are lower bounds over all live bins of the source.
// C is the additional bound when source and target share a bin.
struct Arcs{
 Ban bans[B];binset ready;
 const Tile *source;
 alignas(64) ll A[R],T[R];
 ll C[B][8];
 binset active[B][4];
 void coarse() {
  // Remove redundant T planes in angular order. Restore directions at seams.
  int stack[R],sz=0;
  binset keep[4]={};
  for(int k=0;k<B;k++)for(int a=0;a<4;a++)active[k][a]=bin(k)|bin((k+1)%B);
  for(int c=0;c<R;c++)if(T[c]<INF){
   while(sz>=2){
    int a=stack[sz-2],b=stack[sz-1];
    if(c-a>=B)break;
    ll delta=det(norm[a],norm[c]);
    if(wide(delta)*(T[b]-1)<wide(det(norm[a],norm[b]))*T[c]+wide(det(norm[b],norm[c]))*T[a])break;
    --sz;
    for(int z=a;z<c;z++)active[z%B][b/B]|=bin(b%B);
   }
   stack[sz++]=c;
  }
  for(int i=0;i<sz;i++){int d=stack[i];keep[d/B]|=bin(d%B);}
  for(int k=0;k<B;k++)for(int a=0;a<4;a++)active[k][a]|=keep[a];
 }

 void start(const Tile& t){
  source=&t;ready=0;sources++;
  fill_n(A,R,INF);fill_n(T,R,INF);
  eachbin(u,t.live){
   const auto& p=t.p[u];
   alignas(64) ll m[R];fill_n(m,R,INF);
   for(auto z:p){
    #pragma GCC ivdep
    for(int d=0;d<R;d++)m[d]=min(m[d],nx[d]*z.x+ny[d]*z.y);
   }
   for(int d=0;d<R;d++)A[d]=min(A[d],m[d]+lam[u][d]);
   for(int a=0;a<8;a++){
    int d=(u+(a&1)+(a/2)*B)%R;
    ll y=mid[u][a&1];T[d]=min(T[d],m[d]+y);C[u][a]=m[d]+2*y;
   }
  }
 }
 void make(int k){
  auto& v=bans[k];v.n=0;ready|=bin(k);
  ll lim[R];for(int d=0;d<R;d++)lim[d]=T[d]+lam[k][d];
  for(int a=0;a<8;a++){
   int d=(k+(a&1)+(a/2)*B)%R;
   lim[d]=min(lim[d],A[d]+mid[k][a&1]);
   if(source->live&bin(k))lim[d]=min(lim[d],C[k][a]);
  }
  for(int a=0;a<4;a++)v.lim[a]=lim[a*B];
  #ifdef PLAIN
  for(int d=0;d<R;d++)if(lim[d]<INF)v.f[v.n++]={norm[d],lim[d]};
  #else
  for(int a=0;a<4;a++)eachbin(i,active[k][a]){
   int d=a*B+i;
   v.f[v.n++]={norm[d],lim[d]};
  }
  #endif
 }
} arcs;
struct Cut{int j,a,v;};
// Descendants copy a tile before the first write. The parent stays valid.
struct Layer{
 State t;Tile storage[N];bits changed;
 void start(State base){t=base;changed=0;}
 Tile& edit(int i){if(!(changed&bit(i))){storage[i]=*t[i];t[i]=&storage[i];changed|=bit(i);}return *t[i];}
 bool cut(Cut c,int b){
  auto [i,a,v]=c;Tile &w=edit(i); bool diff=false;
  eachbin(k,w.live){
   if(a<4){if(crop(w.p[k],a+b,v))diff=true;}
   else if(b==0?k>=v:k+1<=v){w.p[k].clear();diff=true;}
  }
  w.refresh();return diff;
 }
};
Layer space[200];bits mask;

// Sweep open intervals. Ends sort before starts at a tie. A five-fold
// overlap forbids the corresponding open strip for any sixth square.
bool cap5(Layer&s,bits&todo){
 for(int axis=0;axis<2;axis++){
  int ev[2*N+2],n=0;
  each(i,mask){
   Tile &t=*s.t[i];if(t.l[axis]<t.r[axis]){
    ev[n++]=2*t.l[axis]+1;ev[n++]=2*t.r[axis];
   }
  }
  if(n<2*(M-1))continue;
  sort(ev,ev+n);int count=0;
  for(int z=0;z<n;z++){
   if(!(ev[z]&1)){count--;continue;}
   if(++count>=M){bands++;return true;}
   if(count!=M-1||z+1==n)continue;
   int lo=(ev[z]-1)/2,hi=ev[z+1]/2;
   if(hi<=lo)continue;
   each(i,mask){
    auto&t=*s.t[i];
    if(t.l[axis]<=lo&&t.r[axis]>=hi)continue;
    int a=2*axis;
    if((axis?t.total.y1:t.total.x1)<=lo-D/2||(axis?t.total.y0:t.total.x0)>=hi+D/2)continue;
    bool diff=false;
    eachbin(k,t.live){
     auto r=t.bounds[k];int low=axis?r.y0:r.x0,high=axis?r.y1:r.x1;
     int c=lo-h[k],d=hi+h[k];
     if(low>=d||high<=c)continue;
     if(low>c&&high<d){s.edit(i).p[k].clear();diff=true;}
     else if(low>c){crop(s.edit(i).p[k],a+1,d);diff=true;}
     else if(high<d){crop(s.edit(i).p[k],a,c);diff=true;}
    }
    if(diff){
     Tile&r=*s.t[i];r.refresh();todo|=bit(i);shavings++;
     if(!r.live){emptyN++;return true;}
    }
   }
  }
 }
 return false;
}
int rounds=4,rootRounds=16;
int searchMode=0;
int passThreshold=3000;
inline bool big(Box a,Box b,int tol){
 return b.x0-a.x0>=tol||b.y0-a.y0>=tol||a.x1-b.x1>=tol||a.y1-b.y1>=tol;
}

bool normal(Layer& s,bits todo,int runs){
 if(cap5(s,todo))return true;
 static Poly out;
 for(int k=0;k<runs&&todo;k++){
  bits next=0;
  int tol=(passThreshold&&runs==rootRounds)?350:passThreshold;
  for( ;todo; ){
   int j=__builtin_ctzll(todo);todo&=todo-1;
   Tile& from=*s.t[j];
   arcs.start(from);
   #ifndef PLAIN
   arcs.coarse();
   #endif
   each(i,nearBy[j]&mask){
    auto&t=*s.t[i];auto bb=t.total,ff=from.total;
    if(bb.x0>=ff.x1+1414214||bb.x1<=ff.x0-1414214||bb.y0>=ff.y1+1414214||bb.y1<=ff.y0-1414214)continue;
    bool diff=false,major=false;
    pairsN++;
    eachbin(u,t.live){
     if(!(arcs.ready&bin(u))){arcs.make(u);}
     auto &ban=arcs.bans[u];
     if(!ban.possible(t.bounds[u]))continue;
     updates++;
     if(ban.remove(t.p[u],out)&&out!=t.p[u]){
      if(!major&&(out.empty()||big(t.bounds[u],bbox(out),tol)))major=true;
      s.edit(i).p[u].swap(out);diff=true;
     }
    }
    if(diff){
     auto&newt=*s.t[i];newt.refresh();changes++;
     if(!newt.live){emptyN++;return true;}
     if((major||passThreshold==0)&&!(todo&bit(i))){next|=bit(i);}
    }
   }
  }
  todo=next;
  if(cap5(s,todo))return true;
 }
 return false;
}

bool reduce(Layer& s,bits todo,int runs){
 if(runs==rootRounds||!(searchMode&1024))return normal(s,todo,runs);
 ll weight[N]={};
 if(cap5(s,todo))return true;
 static Poly out;
 each(i,todo)weight[i]=200000;
 for(int k=0;k<runs*7&&todo;k++){
   int j=__builtin_ctzll(todo);
   each(i,todo)if(weight[i]>weight[j])j=i;
   todo^=bit(j);weight[j]=0;
   Tile& from=*s.t[j];
   arcs.start(from);
   #ifndef PLAIN
   arcs.coarse();
   #endif
   each(i,nearBy[j]&mask){
    auto&t=*s.t[i];auto bb=t.total,ff=from.total;
    if(bb.x0>=ff.x1+1414214||bb.x1<=ff.x0-1414214||bb.y0>=ff.y1+1414214||bb.y1<=ff.y0-1414214)continue;
    bool diff=false;ll score=0;
    pairsN++;
    eachbin(u,t.live){
     if(!(arcs.ready&bin(u))){arcs.make(u);}
     auto &ban=arcs.bans[u];
     if(!ban.possible(t.bounds[u]))continue;
     updates++;
     if(ban.remove(t.p[u],out)&&out!=t.p[u]){
      if(out.empty())score+=60000;
      else{
       auto b=bbox(out),a=t.bounds[u];
       score+=b.x0-a.x0+a.x1-b.x1+b.y0-a.y0+a.y1-b.y1;
      }
      s.edit(i).p[u].swap(out);diff=true;
     }
    }
    if(diff){
     auto&newt=*s.t[i];newt.refresh();changes++;
     if(!newt.live){emptyN++;return true;}
     int extra=size(newt.live);
     weight[i]+=score/max(1,extra);
     if(weight[i]>=passThreshold)todo|=bit(i);
    }
   }

   if((k%5==4||!todo)&&cap5(s,todo))return true;
 }
 return cap5(s,todo);
}
ll bisections=0,emptySide=0,centralEmpty=0,instant=0,lines=0;
int stop=1000000000;
double penalty=.10;

long long full=0,stalled=0,sides=0,peakd=0;
struct Need{
  double val;
  int i;
};
struct Target{
  Need rank[M]{};int axis=-1,v=0;double loss=1e6;
};
// Floating point scores choose the line and six distinct tiles only.
// The partition, forced intervals and final six-tile test use integers.
Target linePick(const Layer&s){
 Target best;
 for(int ax=0;ax<2;ax++){
  int xl[N],xr[N];double weight[N][B],total[N];
  each(i,mask){
   auto&t=*s.t[i];auto r=t.total;
   xl[i]=(ax?r.y0:r.x0)-D/2;xr[i]=(ax?r.y1:r.x1)+D/2;
   double m=0;
   eachbin(k,t.live){
    auto r=t.bounds[k];double a=(r.x1-r.x0+1000.)*(r.y1-r.y0+1000.);
    weight[i][k]=(searchMode&1)?1:a;
    m+=weight[i][k];
   }
   total[i]=1./m;
  }
  auto test=[&](int v){
   if(v<=0||v>=U)return;
   Need q[M];for(auto&c:q)c={2.,-1};
   each(i,mask){
    if(xl[i]>=v||xr[i]<=v)continue;
    auto&t=*s.t[i];double cost=0;
    if(t.l[ax]>=v||t.r[ax]<=v){
     bool hasLeft=false,hasRight=false;
     eachbin(k,t.live){
      auto r=t.bounds[k];
      int l=ax?r.y0:r.x0,u=ax?r.y1:r.x1;
      hasLeft|=u>v-h[k]+1;hasRight|=l<v+h[k]-1;
      int gaps=max(0,v-h[k]+1-l)+max(0,u-v-h[k]+1);
      cost+=weight[i][k]*min(1.,double(gaps)/(u-l+1));
     }
     cost*=total[i];
     if(searchMode&2048){if(!hasLeft||!hasRight||cost>.97)continue;}
     if(searchMode&32){
       double gap=double(max(0,t.l[ax]+1-v)+max(0,v+1-t.r[ax]))/D;
       cost=.35*cost+.65*gap;
     }
     if(searchMode&64){
       double excess=max(0,t.l[ax]+1-v)+max(0,v+1-t.r[ax]);
       double span=(ax?t.total.y1-t.total.y0:t.total.x1-t.total.x0);
       cost=.3*cost+.7*min(1.0,excess/(span+5000));
     }
     cost+=penalty;
    }
    if(cost<q[M-1].val){
      int a=M-1;while(a&&cost<q[a-1].val){q[a]=q[a-1];--a;}
      q[a]={cost,int(i)};
    }
   }
   if(q[M-1].i<0)return;
   double loss=0;for(auto&r:q)loss+=r.val;
   if(searchMode&128)loss+=q[M-1].val;
   if(loss<best.loss&&q[M-1].val<.99+penalty){
    best.axis=ax;best.v=v;best.loss=loss;copy_n(q,M,best.rank);
   }
  };
  for(int z=5;z<=10*M-5;z++)test(z*100000);
  each(i,mask){test(s.t[i]->l[ax]+1);test(s.t[i]->r[ax]-1);}
  if(best.axis==ax){
   int v=best.v;for(int z=-8;z<=8;z++)test(v+z*8000);
   v=best.v;for(int z=-4;z<=4;z++)test(v+z*1000);
  }
 }
 return best;
}
// Per bin we cover the whole coordinate axis by three closed intervals.
// side = -1, 0, +1 selects low, central, high. Adjacent endpoints overlap.
bool bandCut(Layer& ch,int i,int axis,int v,int side){
 auto&t=ch.edit(i);
 bool changed=false;
 eachbin(k,t.live){
  int a=v-h[k]+1,b=v+h[k]-1;
  if(side<=0)changed|=crop(t.p[k],axis*2+(side==0),a);
  if(side>=0)changed|=crop(t.p[k],axis*2+(side==1),b);
 }
 t.refresh();return changed;
}

// Necessary condition for 42 squares at side 7 (the near-grid lemma). Sort the centres by x into
// seven groups of six, and by y likewise. Not all 14 groups can be narrow. "Narrow" means at most
// WIDE for the vacancy patterns in `good`, MIDDLE for every other pattern but one, SMALL always.
// The interval calculation is adapted from rankcut.h by Joost de Winter (s30_proof).
namespace rankcut {
constexpr int WIDE=414213,MIDDLE=80000,SMALL=40000,G=M-1,P=M*G;
bool on=false;
set<string> good;const char* last="1564023";set<string> lastOnes;
ll calls=0,ended=0,trims=0;
struct Interval{int a=-1,b=U+1;};
using Pair=pair<int,int>;
vector<string> images(const string&p){
 string q(M,'0');for(int i=0;i<M;i++)q[p[i]-'0']=char('0'+i);
 vector<string> out;
 for(string w:{p,q,string(p.rbegin(),p.rend()),string(q.rbegin(),q.rend())}){out.push_back(w);for(char&c:w)c=char('0'+M-1-(c-'0'));out.push_back(w);}
 return out;
}
void load(const char*file){
 ifstream f(file);string w;while(f>>w)for(auto&x:images(w))good.insert(x);
 for(auto&x:images(last)){lastOnes.insert(x);good.erase(x);}
 if(good.empty())throw runtime_error("pattern list");
}
struct Sorted{Pair low[P],high[P];int li[N],hi[N];};
void sortEnds(Layer&s,int ax,Sorted&z){
 int n=0;
 each(i,mask){
  if(n>=P)throw runtime_error("rank population");
  auto q=s.t[i]->total;
  z.low[n]={ax?q.y0:q.x0,int(i)};z.high[n]={ax?q.y1:q.x1,int(i)};n++;
 }
 if(n!=P)throw runtime_error("rank population");
 sort(z.low,z.low+n);sort(z.high,z.high+n);
 for(int j=0;j<n;j++){z.li[z.low[j].second]=j;z.hi[z.high[j].second]=j;}
}
// If every tile can belong to only one group on each axis, return the vacancy pattern.
string pattern(Layer&s,Sorted*z){
 int label[2][N];
 for(int ax=0;ax<2;ax++)each(i,mask){
  auto q=s.t[i]->total;int a=ax?q.y0:q.x0,b=ax?q.y1:q.x1,found=-1;
  for(int r=0;r<M;r++)if(z[ax].low[r*G].first<=b&&z[ax].high[r*G+G-1].first>=a){if(found>=0)return "";found=r;}
  if(found<0)return "";
  label[ax][i]=found;
 }
 int row[M];fill_n(row,M,0);
 each(i,mask){int b=1<<label[0][i];if(row[label[1][i]]&b)return "";row[label[1][i]]|=b;}
 string w;for(int y=0;y<M;y++){int v=((1<<M)-1)&~row[y];if(__builtin_popcount(v)!=1)return "";w+=char('0'+__builtin_ctz(v));}
 return w;
}
bool bounds(const Sorted&z,int W,Interval banned[N][2],int ax){
 bool narrow=true;
 for(int r=0;r<P;r+=G)if(z.high[r+G-1].first-z.low[r].first>W)narrow=false;
 if(narrow)return true;
 each(i,mask){
  auto l=[&](int j){return j<0?-1:z.low[j+(j>=z.li[i])].first;};
  auto h=[&](int j){return j>=P-1?U+1:z.high[j+(j>=z.hi[i])].first;};
  auto&v=banned[i][ax];
  for(int r=0;r<P;r+=G){
   int a=h(r+G-2),b=h(r+G-1),c=l(r-1),d=l(r);
   if(a<d)throw runtime_error("rank order");
   if(a>d+W){v.a=U+1;break;}
   if(c<a-W)v.a=max(v.a,a-W);
   if(b>d+W)v.b=min(v.b,d+W);
  }
 }
 return false;
}
bool visit(Layer&s,bits&todo){
 ++calls;static Sorted z[2];Interval box[N][2]{};
 sortEnds(s,0,z[0]);sortEnds(s,1,z[1]);
 string w=pattern(s,z);
 int W=w.empty()?SMALL:good.count(w)?WIDE:lastOnes.count(w)?SMALL:MIDDLE;
 bool u=bounds(z[0],W,box,0),v=bounds(z[1],W,box,1);
 if(u&&v){++ended;return true;}
 static Poly out;static Ban ban;
 each(i,mask){
  auto x=box[i][0],y=box[i][1];
  if(x.a>=x.b||y.a>=y.b)continue;
  auto clear=[&](Box b){return b.x1<=x.a||b.x0>=x.b||b.y1<=y.a||b.y0>=y.b;};
  auto&t=*s.t[i];if(clear(t.total))continue;
  ban.n=4;ban.f[0]={{1,0},x.b};ban.f[1]={{-1,0},-x.a};ban.f[2]={{0,1},y.b};ban.f[3]={{0,-1},-y.a};
  bool diff=false;binset live=t.live;
  eachbin(k,live){
   auto&w=*s.t[i];
   if(!clear(w.bounds[k])&&ban.remove(w.p[k],out)&&out!=w.p[k]){s.edit(i).p[k].swap(out);diff=true;++trims;}
  }
  if(diff){auto&a=s.edit(i);a.refresh();todo|=bit(i);if(!a.live){++ended;return true;}}
 }
 return false;
}
}
bool over=false;double CPU=getenv("CPU")?atof(getenv("CPU")):0;double ANG=getenv("ANG")?atof(getenv("ANG")):0;bool ALW=getenv("ALW");int LOOK=getenv("LOOK")?atoi(getenv("LOOK")):1;const int LAYERX=198;double sh[200],doneShare=0;
void search(int d){
 if(nodes>=stop||(CPU>0&&(nodes%16==0||over)&&(over=over||double(clock())/CLOCKS_PER_SEC>CPU))){stalled++;return;}
 if(d==0)sh[0]=1;struct Tally{int d;ll st,fa;double kids;Tally(int d):d(d),st(stalled),fa(failed),kids(doneShare){}~Tally(){if(stalled==st&&failed==fa)doneShare=kids+sh[d];}} tally(d);
 auto& par=space[d];nodes++;peakd=max(peakd,ll(d));
 if(d>=190){failed++;leaves++;return;}
 if(rankcut::on&&d>=3){
  bits todo=0;
  if(rankcut::visit(par,todo)){bands++;leaves++;return;}
  if(todo&&reduce(par,todo,rounds)){leaves++;return;}
 }
 if(d>0&&(searchMode&16)&&(d%3==0)){
  if(reduce(par,mask,5)){leaves++;return;}
 }
 Target tar=linePick(par);
 if(tar.axis<0||tar.loss>((searchMode&1024)?1.90:1.45)){
  if(reduce(par,mask,6)){leaves++;return;}
  tar=linePick(par);
 }
 if(d>=7&&(searchMode&256)){
  if(reduce(par,mask,12)){leaves++;return;}
  tar=linePick(par);
 }
 if((searchMode&512)&&(ALW||d>=10||tar.axis<0||tar.loss>2.45)){
  double highest=0;int best=-1,kind=-1,v=0;
  struct Cand{double w;int i,kind,v;};vector<Cand> cs;
  each(i,mask){
    auto&t=*par.t[i];
    for(int ax=0;ax<2;ax++){
     int l=ax?t.total.y0:t.total.x0,u=ax?t.total.y1:t.total.x1;
     cs.push_back({double(u-l),int(i),ax*2,(l+u)/2});
    }
    int cnt=size(t.live);
    if(ANG>0&&cnt>1){int half=0,at=0;auto live=t.live;eachbin(k,live){if(half==cnt/2)at=k;half++;}cs.push_back({ANG*1e6*cnt/B,int(i),4,at});}
  }
  sort(cs.begin(),cs.end(),[](const Cand&a,const Cand&b){return a.w!=b.w?a.w>b.w:a.i!=b.i?a.i<b.i:a.kind<b.kind;});
  if(!cs.empty()){highest=cs[0].w;best=cs[0].i;kind=cs[0].kind;v=cs[0].v;}
  if(LOOK>1&&highest>1000){
   // lookahead: choose the split whose two children shrink most after one short pass. Only the choice depends on it.
   auto size0=[&](Layer&L){double z=0;each(i,mask){auto&t=*L.t[i];z+=log(double(t.total.x1-t.total.x0+2000))+log(double(t.total.y1-t.total.y0+2000))+.5*log(double(size(t.live)));}return z;};
   double base=size0(par),top=-1;auto keepN=emptyN;auto keepB=bands;auto keepS=sources;Layer&ch=space[LAYERX];
   for(int q=0;q<LOOK&&q<int(cs.size());q++){
    if(cs[q].w<1000||cs[q].w<.3*highest)break;
    double g[2];
    for(int b=0;b<2;b++){
     ch.start(par.t);ch.cut({cs[q].i,cs[q].kind,cs[q].v},b);
     if(!ch.t[cs[q].i]->live||reduce(ch,bit(cs[q].i),1))g[b]=30;else g[b]=min(30.,base-size0(ch));
    }
    double sc=min(g[0],g[1])*3+max(g[0],g[1]);
    emptyN=keepN;bands=keepB;sources=keepS;
    if(sc>top){top=sc;best=cs[q].i;kind=cs[q].kind;v=cs[q].v;}
   }
  }
  if(best>=0&&highest>1000){
   bisections++;
   for(int b=0;b<2;b++){
    auto&ch=space[d+1];ch.start(par.t);ch.cut({best,kind,v},b);
    sh[d+1]=sh[d]/2;
    if(!ch.t[best]->live){instant++;leaves++;doneShare+=sh[d+1];continue;}
    if(reduce(ch,bit(best),rounds)){leaves++;doneShare+=sh[d+1];continue;}
    search(d+1);
   }
   return;
  }
 }
 if(tar.axis<0||tar.loss>LOSS){
  failed++;leaves++;return;
 }
 // Branch on the first exception. All previous ones must stay central.
 lines++;
 bits touched=0;
 for(int c=0;c<M;c++){
   int i=tar.rank[(searchMode&4)?M-1-c:c].i;
   if(tar.rank[(searchMode&4)?M-1-c:c].val==0){
    if(!(par.t[i]->l[tar.axis]<tar.v&&tar.v<par.t[i]->r[tar.axis]))throw runtime_error("unforced tile");
    continue;
   }
   for(int side:{-1,1}){
    auto&ch=space[d+1];ch.start(par.t);
    bool changed=bandCut(ch,i,tar.axis,tar.v,side);
    sh[d+1]=sh[d]/(2*M);
    if(!ch.t[i]->live){emptySide++;leaves++;doneShare+=sh[d+1];continue;}
    sides++;
    if(reduce(ch,touched|bit(i),rounds)){leaves++;doneShare+=sh[d+1];continue;}
    if(!changed&&!touched){failed++;leaves++;continue;}
    search(d+1);
   }
   if(bandCut(par,i,tar.axis,tar.v,0))touched|=bit(i);
   if(!par.t[i]->live){centralEmpty++;leaves++;return;}
   if((searchMode&8)&&touched){
    if(reduce(par,touched,2)){leaves++;return;}
    touched=0;
   }
 }
 bits group=0;
 for(auto r:tar.rank){
  if(r.i<0||!(mask&bit(r.i))||(group&bit(r.i)))throw runtime_error("invalid band group");
  group|=bit(r.i);
  const Tile&t=*par.t[r.i];
  if(!t.live||t.l[tar.axis]>=tar.v||t.r[tar.axis]<=tar.v)throw runtime_error("invalid band");
 }
 full++;
}


int refl[2][N];
void reflections(){for(int a=0;a<2;a++)for(int i=0;i<N;i++){Pt p=mark[i];(a?p.y:p.x)=U-(a?p.y:p.x);
 int f=-1;for(int j=0;j<N;j++)if(mark[j]==p)f=j;if(f<0)throw runtime_error("refl");refl[a][i]=f;}}
vector<bits> masks(int vac){
 set<bits> all;
 vector<int> c(vac);
 auto rec=[&](auto&self,int at,int from)->void{
  if(at==vac){bits m=0,lo=~bits(0);for(int x:c)m|=bit(x);
   for(int g=0;g<4;g++){bits w=0;for(int x:c){int y=x;if(g&1)y=refl[0][y];if(g&2)y=refl[1][y];w|=bit(y);}lo=min(lo,w);}
   if(lo==m)all.insert((bit(N)-1)^m);return;}
  for(int x=from;x<N;x++){c[at]=x;self(self,at+1,x+1);}};
 rec(rec,0,0);
 return {all.begin(),all.end()};
}
int main(int argc,char**argv){
 if(argc<2||argc>8)return 2;
 init();reflections();int vac=getenv("VAC")?atoi(getenv("VAC")):2;if(getenv("LOSS"))LOSS=atof(getenv("LOSS"));
 if(string(argv[1])=="count"){cout<<masks(vac).size()<<endl;return 0;}
 int idx=stoi(argv[1]);
 if(argc>2)rounds=stoi(argv[2]);if(argc>3)rootRounds=stoi(argv[3]);
 if(argc>4)stop=stoi(argv[4]);if(argc>5)searchMode=stoi(argv[5]);if(argc>6)penalty=stoi(argv[6])/1000.;
 if(argc>7)passThreshold=stoi(argv[7]);
 if(penalty<=0||penalty>.5||passThreshold<0||rounds<1||rounds>100||rootRounds<1||rootRounds>100)throw runtime_error("settings");
 int cut=-1;
 if(getenv("WIT")){ // control: a real packing, lines "mark bin x y"; every true centre must survive
  ifstream w(getenv("WIT"));int i,k;ll x,y;mask=0;vector<array<ll,4>> ws;while(w>>i>>k>>x>>y){mask|=bit(i);ws.push_back({i,k,x,y});}
  State q;for(int i=0;i<N;i++)q[i]=&initial[i];auto&s=space[0];s.start(q);
  auto ok=[&](const char*w){for(auto a:ws){const Poly&p=s.t[a[0]]->p[a[1]];Pt c{int(a[2]),int(a[3])};bool in=p.size()>=3;
    for(size_t j=0;in&&j<p.size();j++)if(det(p[(j+1)%p.size()]-p[j],c-p[j])<-20000000)in=false;
    if(!in){cout<<"CONTROL FAIL "<<w<<" mark "<<a[0]<<endl;return false;}}return true;};
  if(!ok("initial"))return 3; if(reduce(s,mask,rootRounds)){cout<<"CONTROL FAIL refuted real packing"<<endl;return 3;}
  if(!ok("reduced"))return 3;
  if(argc>4){search(0);if(!failed&&!stalled){cout<<"CONTROL FAIL search closed"<<endl;return 3;}}
  cout<<"CONTROL OK "<<ws.size()<<" squares"<<endl;return 0;}
 mask=masks(vac).at(idx);
 if(getenv("RANK")){if(vac!=3||U!=7000000)throw runtime_error("the near-grid lemma is for 42 squares at side 7");rankcut::load(getenv("RANK"));rankcut::on=true;}
 State initialSet;for(int i=0;i<N;i++)initialSet[i]=&initial[i];
 auto&s=space[0];s.start(initialSet);
 bool sy[2];for(int a=0;a<2;a++){sy[a]=true;each(i,mask)if(!(mask&bit(refl[a][i])))sy[a]=false;}
 int centre=22;if(!(mark[centre]==Pt{U/2,U/2}))throw runtime_error("centre");
 if((sy[0]||sy[1])&&(mask&bit(centre))){cut=centre;for(int a=0;a<2;a++)if(sy[a])s.cut({centre,2*a,U/2},0);}
 else for(int a=0;a<2&&cut<0;a++)if(sy[a])each(i,mask)if(refl[a][i]==int(i)){cut=i;s.cut({int(i),2*a,U/2},0);break;}

 auto st=clock();
 bool done=reduce(s,mask,rootRounds);double sec0=double(clock()-st)/CLOCKS_PER_SEC;
 if(!done)search(0);else leaves++;
 double sec=double(clock()-st)/CLOCKS_PER_SEC;
 bool success=!failed&&!stalled;
 // An exception split has a central child plus every tested side child.
 // Every terminal state must have a reason and each tree must balance.
 if(success && (leaves+full!=1+bisections+sides+emptySide ||
                 leaves!=emptyN+bands+centralEmpty+instant+emptySide))
    throw runtime_error("unbalanced proof tree");
 long peakKB=0;
 #if defined(__linux__)
 struct rusage usage{};
 if(!getrusage(RUSAGE_SELF,&usage))peakKB=usage.ru_maxrss;
 #endif
 cout<<(success?"PASS":"INCOMPLETE")<<" "<<idx<<" "<<hex<<mask<<dec<<" "<<cut<<" "<<rounds<<" "<<rootRounds<<" "<<searchMode<<" "<<lround(penalty*1000)<<" "<<nodes<<" "<<full<<" "<<sides<<" "<<leaves<<" "<<emptyN<<" "<<bands<<" "<<peakd<<" "<<stalled<<" "<<failed<<" "<<fixed<<setprecision(6)<<sec<<" "<<sec0<<" "<<sources<<" "<<passThreshold
     <<" "<<rankcut::calls<<" "<<rankcut::ended<<" "<<rankcut::trims<<" "<<lines<<" "<<bisections<<" "<<emptySide<<" "<<centralEmpty<<" "<<instant<<" "<<peakKB<<" share "<<scientific<<doneShare<<endl;
 return success?0:1;
}
