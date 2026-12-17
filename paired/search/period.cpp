#define PERIODIC_SEARCH
#include "twod.cpp"
constexpr int Hmax=7,Pmax=32,NEG=-1000;
int H,P,T,lo,lim,edge;
int F[LX][LX][Pmax][Hmax+4],low[LX];
int cap(int a,int b,int m,int d){
 if(d<low[a]+low[b])return NEG;
 return m/P*T+F[a][b][m%P][min(H,d)+2];
}
int price(int a,int b,int m,int n){
 for(int d=low[a]+low[b];d<=H;d++)if(n<=cap(a,b,m,d))return d;
 return BAD;
}
int fail(int a,int b,int m,int n,int d){
 auto [A,r,s]=lab[a];
 if(r){
 for(int x=0;x<=8;x++)for(int y=0;y<=15;y++)for(int c=0;c<=(x&&y);c++){
 if(!x&&!y)continue;
 auto [l,w,k]=rules[a][x][y][c]; if(w<0)continue;
 int h=G[x][y][l][c]-k-c+1;
 if(h<=d+2&&n-y+c<=cap(w,b,m-x,d-h))return 0;}
 }
 for(int i=1;i<=edge+P;i++){
 int l=999,z=r&&i>=r?s:0;
 int hi=T*i/P;
 for(int x=max(0,i-2);x<=i+2;x++)for(int y=max(0,hi-6);y<=hi+6;y++)for(int c=0;c<=(x&&y);c++){
 if(!x&&!y)continue;
 if(x<i?y-c<=z:y>=l)continue;
 auto [left,w,k]=rules[a][x][y][c];if(w<0)continue;
 int h=(i<=edge?G[x][y][left][c]:price(left,c,x,y))-k-c;
 if(h>d+2||n-y+c>cap(w,b,m-x,d-h))continue;
 if(x<i)z=max(z,y-c);else l=min(l,y);
 }
 if(l>z&&a<2&&i<=17){
  while(l>z&&z<29){
  int j=z+1;
  bool good=false;
  if(i<=5&&j<=8&&indexer[a][i][j]>=0 && n<=cap(indexer[a][i][j],b,m,d))good=true;
  for(int x=i;x<=27&&!good;x++)for(int y=j;y<=52&&!good;y++)for(int c=0;c<2;c++){
  int h=min(D[x][y][a][c][id(i,j,0)],D[x][y][a][c][id(i,j,1)])-c;
  if(n-y+c<=cap(c,b,m-x,d-h))good=true;}
  if(!good)break;
  z++;}
 }
 if(l>z)return i*100+z+1;
 }
 return 0;
}
void seed(){
 for(int a=2;a<ns;a++){
 auto [A,r,s]=lab[a];low[a]=99;
 for(int x=0;x<r;x++)for(int y=s;y<=11;y++)for(int c=0;c<=(x>0);c++)
 if(y-c>=s&&y-c-x>=-2&&y-c-x<=7)low[a]=min(low[a],G[x][y][A][c]-c);}
 for(int a=0;a<ns;a++)for(int b=0;b<ns;b++)
 for(int t=0;t<P;t++)for(int d=low[a]+low[b];d<=H;d++){
 int v=t*T/P+3*d+12;
 for(int m=lo;m<=lim;m++)if(m%P==t){
 int n=3*m/2;while(n<=NY&&G[m][n][a][b]<=d)n++;
 v=min(v,n-1-m/P*T);}
 F[a][b][t][d+2]=v;
 }
}
void optimize(){
 int base=(160+P-1)/P*P;
 for(int it=0;it<50;it++){
 int change=0,z=0,dead=0;
 for(int a=ns-1;a>=0;a--)for(int b=ns-1;b>=a;b--)
 for(int d=low[a]+low[b];d<=H;d++)for(int t=0;t<P;t++){
 int &v=F[a][b][t][d+2];if(v==NEG)continue;
 int m=base+t,n=base/P*T+v;
 int f=fail(a,b,m,n,d);if(!f&&a!=b)f=fail(b,a,m,n,d);
 if(f){
 if(!a&&!b&&!d&&!z){z++;cerr<<"fail "<<f<<" at "<<t<<" ";}
 v--;if(v<t*T/P-10)v=NEG,dead++;
 F[b][a][t][d+2]=v; change++;}
 }
 cerr<<it<<" "<<change<<" dead "<<dead<<" O ";
 for(int t=0;t<P;t++)cerr<<F[0][0][t][2]-t*T/P<<" ";
 cerr<<endl;
 if(!change||F[0][0][0][2]<-2)break;
 }
}
int main(int argc,char**argv){
 int mode=atoi(argv[1]);P=atoi(argv[2]);T=atoi(argv[3]);H=atoi(argv[4]);lo=atoi(argv[5]);lim=atoi(argv[6]);edge=lo+1;
 init2(mode);ifstream(argv[7],ios::binary).read((char*)G,sizeof(G));
 seed();optimize();ofstream(argv[8],ios::binary).write((char*)F,sizeof(F));
}
