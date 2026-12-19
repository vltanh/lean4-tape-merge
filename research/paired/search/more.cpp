#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int N=84,M=50, I=18,J=30,INF=1000;
int K=5,L=8;
struct State {int m,n,a,b;};
// id 0 no known, + q means A_i<B_j, - q means B_j<A_i. use 2*(i-1)*J+2*j-1+g
inline int id(int i,int j,int g){return 2*((i-1)*J+j)-1+g;}
constexpr int S=2*I*J+1;
short D[M+2][N+2][2][2][S];
struct Q{int i,j,g;};
Q qs[S];
inline int eval(int m,int n,int a,int b,int f){
 auto &here=D[m][n][a][b];
 if(!m || !n)return (n==0&&(a||b))||f?INF:m+n-1;
 if(n==1&&a&&b)return INF;
 auto [i,j,g]=qs[f];
 if(f&&(i>m||j>n||(a&&j==1&&!g)||(b&&j==n&&g)))return INF;
 static int lt[M+2][N+2],gt[M+2][N+2];
 for(int r=1;r<=m;r++) for(int c=1;c<=n;c++)lt[r][c]=gt[r][c]=INF;
 int cross=INF;
 for(int x=0;x<=m;x++)for(int y=0;y<=n;y++){
 if(!(x+y)||(x==m&&y==n))continue;
 for(int c=0;c<=(x&&y&&x<m);c++){
 int z=0,w=0;
 if(f){
 if(i<=x&&j<=y) z=f;
 else if(i>x&&j>y-c) w=id(i-x,j-y+c,g);
 else if((i>x)!=g)continue;
 }
 int h=D[x][y][a][c][z]+D[m-x][n-y+c][c][b][w]-c;
 if(h>=INF-1)continue;
 if(f&&!z&&!w)cross=min(cross,h+1);
 if(x>0&&y<n)lt[x][y+1]=min(lt[x][y+1],h);
 if(x<m&&y>c)gt[x+1][y-c]=min(gt[x+1][y-c],h);
 }}
 for(int x=m;x>=1;x--)for(int y=1;y<=n;y++){
 if(x<m)lt[x][y]=min(lt[x][y],lt[x+1][y]);
 if(y>1)lt[x][y]=min(lt[x][y],lt[x][y-1]);
 }
 int res=-100;
 for(int x=1;x<=m;x++)for(int y=n;y>=1;y--){
 if(x>1)gt[x][y]=min(gt[x][y],gt[x-1][y]);
 if(y<n)gt[x][y]=min(gt[x][y],gt[x][y+1]);
 if(f&&(!g?(x<=i&&y>=j):(x>=i&&y<=j)))continue;
 int h=min(lt[x][y],gt[x][y]);
 if(!f){
 if(m<=27&&n<=52&&x<=K&&y<=L)h=min(h,min(here[id(x,y,0)],here[id(x,y,1)])-1);
 int r=m+1-x,s=n+1-y;
 if(m<=27&&n<=52&&r<=K&&s<=L)h=min(h,min(D[m][n][b][a][id(r,s,0)],D[m][n][b][a][id(r,s,1)])-1);
 }
 if(!f&&h>res&&(m>27||n>52)){
 for(int rev=0;rev<=1&&h>res;rev++){
 int i1=rev?m+1-x:x,j1=rev?n+1-y:y;
 if(i1>K||j1>L)continue;
 int l=rev?b:a,r=rev?a:b;
 for(int p=i1;p<=min(m-1,27)&&h>res;p++)for(int q=j1;q<=min(n-1,52)&&h>res;q++)for(int c=0;c<=1;c++){
 int val=min(D[p][q][l][c][id(i1,j1,0)],D[p][q][l][c][id(i1,j1,1)])+D[m-p][n-q+c][c][r][0]-c;
 h=min(h,val);
 }
 }
 }
 res=max(res,h);
 }
 if(res==-100)return m+n-1;assert(f||res>=0);
 return min(cross,res);
}
int main(int argc,char**argv){
 int maxm=atoi(argv[1]),maxn=atoi(argv[2]);K=atoi(argv[3]);L=atoi(argv[4]);
 for(int i=1;i<=K;i++)for(int j=1;j<=L;j++)for(int g=0;g<=1;g++)qs[id(i,j,g)]={i,j,g};
 for(int m=0;m<=maxm;m++){
 for(int n=0;n<=maxn;n++){
 if(m<=27&&n<=52)for(int a=0;a<=1;a++)for(int b=0;b<=1;b++)for(int i=1;i<=min(m,K);i++)for(int j=1;j<=min(n,L);j++)for(int g=0;g<=1;g++){
 int f=id(i,j,g);D[m][n][a][b][f]=eval(m,n,a,b,f);}
 for(int a=0;a<=1;a++)for(int b=0;b<=1;b++)
 D[m][n][a][b][0]=eval(m,n,a,b,0);
 }
 if(m){
 cout<<m<<" "<<(11*m+6)/7-(m%14==9)<<" : ";
 for(int a=0;a<=1;a++)for(int b=0;b<=a;b++){
 for(int h=0;h<=3;h++){
 int u=0;for(int n=m;n<=maxn;n++)if(D[m][n][a][b][0]<=h)u=n;
 cout<<u<<" ";}
 cout<<" / ";
 }
 cout<<endl;}
 }
 ofstream o(string(argv[5]),ios::binary);o.write((char*)D,sizeof(D));return 0;
}
