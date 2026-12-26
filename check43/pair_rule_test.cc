// Independent test of the pair rule and the starting tiles in check43.cc, with plain geometry of its own.
// g++ -O3 -march=native -std=c++17 -D_USE_MATH_DEFINES -DSIDE=6940000 -DBINS=128 -DROUNDS=150000 pair_rule_test.cc -o pair_rule_test
#define main main_orig
#include "check43.cc"
#undef main
#include <random>
#include <cstdio>
#include <cmath>
using namespace std;
static mt19937_64 g(7);
double U01(){return uniform_real_distribution<double>(0,1)(g);}
struct Sq{double x,y,t;};
// signed separation: >0 disjoint, <0 overlapping depth, of two unit squares
double sep(Sq a,Sq b){double best=-9;for(int s=0;s<2;s++){for(int q=0;q<2;q++){double t=a.t+q*M_PI/2;double nx=cos(t),ny=sin(t);double d=fabs(nx*(b.x-a.x)+ny*(b.y-a.y));double r=(fabs(cos(b.t-t))+fabs(sin(b.t-t)))/2;best=max(best,d-.5-r);}swap(a,b);}return best;}
double angle(int k,double f){return 2*atan((k+f)/double(B));}   // f in [0,1] in tan-half
int main(){
 init();
 // bins cover [0,90] and are read back in the right place
 for(int k=0;k<B;k++){binset b=bin(k);if(lowest(b)!=k||size(b)!=1){puts("BIT FAIL");return 1;}binset c=b|bin(B-1);if(lowest(c)!=k||size(c)!=(k==B-1?1:2)){puts("BIT FAIL2");return 1;}}
 {binset all=0;int n=0,p=-1;for(int k=0;k<B;k++)all|=bin(k);eachbin(k,all){if(k!=p+1){puts("ORDER");return 1;}p=k;n++;}printf("bins %d size %d visited %d\n",B,size(all),n);}
 // depth: chord at offset h[k] from the centre is >= 1 for every angle in the bin; support and mid
 double wd=9,wl=9,wm=9;
 for(int k=0;k<B;k++)for(int i=0;i<=20;i++){double t=angle(k,i/20.),c=cos(t),s=sin(t);
  double off=h[k]/1e6;double chord=(c*s<1e-9)?1:min(1/max(c,s),((c+s)/2-off)/(c*s));wd=min(wd,chord-1);
  for(int d=0;d<R;d++){double n=hypot(norm[d].x,norm[d].y),a=atan2(norm[d].y,norm[d].x);wl=min(wl,(fabs(cos(a-t))+fabs(sin(a-t)))/2-lam[k][d]/n/1e6);}}
 printf("least chord-1 %.2e, least support slack %.2e\n",wd,wl);
 // pair rule
 long removed=0,kept=0,bad=0,tests=0;double worst=-9;long near=0,seen=0;
 static Tile T0;
 for(int it=0;it<ROUNDS;it++){
  for(auto&p:T0.p)p.clear();
  int nb=1+g()%4,k0=g()%B;double cx=3.4,cy=3.4,w=pow(10,-1-3*U01());
  for(int q=0;q<nb;q++){int k=(g()%3)?min<int>(B-1,k0+g()%3):g()%B;Poly raw,p;int m=1+g()%6;for(int z=0;z<m;z++)raw.push_back({int(1e6*(cx+w*(U01()-.5))),int(1e6*(cy+w*(U01()-.5)))});hull(p,raw);T0.p[k]=p;}
  T0.refresh();arcs.start(T0);arcs.coarse();
  for(int r=0;r<6;r++){int k=(g()%3)?min<int>(B-1,max<int>(0,k0-1+g()%4)):g()%B;arcs.make(k);auto&ban=arcs.bans[k];
   double dir=2*M_PI*U01(),dx=cos(dir),dy=sin(dir);
   auto forb=[&](double rad){Pt p{int(1e6*(cx+rad*dx)),int(1e6*(cy+rad*dy))};for(int j=0;j<ban.n;j++)if(dot(ban.f[j].a,p)>=ban.f[j].c)return false;return ban.n>0;};
   double lo=0,hi=2;if(!forb(0)){kept++;continue;}for(int z=0;z<24;z++){double m=(lo+hi)/2;(forb(m)?lo:hi)=m;}
   removed++;Pt P{int(1e6*(cx+lo*dx)),int(1e6*(cy+lo*dy))};
   double tight=-9;
   for(int s=0;s<200;s++){double f=(s&1)?double(g()%2):U01();Sq a{P.x/1e6,P.y/1e6,angle(k,f)};
    int u;do u=g()%B;while(T0.p[u].empty());
    if(s==0||1){int c=g()%size(T0.live);binset l=T0.live;while(c--)l&=l-1;u=lowest(l);}
    auto&p=T0.p[u];double W=0,x=0,y=0;if(s&2){auto z=p[g()%p.size()];x=z.x;y=z.y;W=1;}else for(auto z:p){double e=-log(U01());W+=e;x+=e*z.x;y+=e*z.y;}
    Sq b{x/W/1e6,y/W/1e6,angle(u,(s&4)?double(g()%2):U01())};double v=sep(a,b);tests++;tight=max(tight,v);}
   worst=max(worst,tight);if(tight>1e-9)bad++;if(tight>-.02)near++;
  }}
 printf("removed %ld kept %ld pose pairs %ld VIOLATIONS %ld largest separation %.2e near-tight %ld\n",removed,kept,tests,bad,worst,near);
 // starting tiles: a random pose that owns mark i (nearest covered in its own frame) must be in the tile
 long own=0,miss=0;for(int it=0;it<400000;it++){double t=M_PI/2*U01(),c=cos(t),s=sin(t),r=(c+s)/2,L=U/1e6;double x=r+(L-2*r)*U01(),y=r+(L-2*r)*U01();int bi=-1;double bd=9;for(int i=0;i<N;i++){double X=mark[i].x/1e6-x,Y=mark[i].y/1e6-y;double d=max(fabs(c*X+s*Y),fabs(c*Y-s*X));if(d<bd){bd=d;bi=i;}}
  if(bd>.5){puts("UNCOVERED");miss++;continue;}int k=min(B-1,int(tan(t/2)*B));auto&p=initial[bi].p[k];Pt C{int(lround(x*1e6)),int(lround(y*1e6))};bool in=p.size()>=3;for(size_t j=0;in&&j<p.size();j++)if(det(p[(j+1)%p.size()]-p[j],C-p[j])<-4000000)in=false;own++;if(!in)miss++;}
 printf("starting tiles: %ld poses, %ld missing\n",own,miss);
}
