#define main prevmore
#include "more.cpp"
#undef main
constexpr int MX=84,NY=155,LX=48;
struct Label{int a,r,s;};
vector<Label> lab={{0,0,0},{1,0,0}};
int ns, indexer[2][10][16];
void labels(int mode){
 if(mode>0){
 int vec[]={58,47,35,56,45,33,23,54,44,43,32,42,57,46,34,31,22,53,24,11,12,21}; for(int z=0;z<22;z++){if(!((mode>>z)&1))continue;int v=vec[z];
 for(int a:{0,1}) lab.push_back({a,v/10,v%10});
 
 }}
 ns=lab.size(); memset(indexer,-1,sizeof(indexer));
 for(int i=0;i<ns;i++){auto [a,r,s]=lab[i];indexer[a][r][s]=i;}
}
signed char G[MX+1][NY+1][LX][LX];
constexpr int BAD=90;
struct Move{int l,w,credit;};
Move rules[LX][MX+1][NY+1][2];
Move cut(int z,int x,int y,int c){
 auto [a,r,s]=lab[z];
 if(!r || (r<=x&&s<=y))return {z,c,0};
 if(r>x&&s>y-c)return {a,indexer[c][r-x][s-y+c],0};
 if(r>x)return {a,c,1};
 return {-1,-1,0};
}
int late(int m,int n,int a,int b,int i,int j,int h,int res){
 if(a>1||i>17||j>29)return h;
 for(int x=i;x<=min(27,m-1)&&h>res;x++)
 for(int y=j;y<=min(52,n)&&h>res;y++)for(int c=0;c<2;c++){
 int t=min(D[x][y][a][c][id(i,j,0)],D[x][y][a][c][id(i,j,1)]);
 if(t>h+c+1)continue;
 h=min(h,t+G[m-x][n-y+c][c][b]-c);
 }
 return h;
}
int pref(int m,int n,int a,int b){
 if(b<2 && m<=27 && n<=52 && a>=2){
 auto [p,i,j]=lab[a]; if(i<=m&&j<=n)return D[m][n][p][b][id(i,j,1)]-1;
 }
 return BAD;
}
int eval2(int m,int n,int a,int b){
 auto [A,r,s]=lab[a];auto [B,t,f]=lab[b];
 if(m<r+t||n<s+f||(r&&B&&s==n)||(t&&A&&f==n))return BAD;
 int best=min(pref(m,n,a,b),pref(m,n,b,a));
 if(a<2&&b<2&&m<=50&&n<=84)best=min<int>(best,D[m][n][a][b][0]);
 if(!m||!n)return min(BAD,best);
 if(a<2&&b<2&&m>=1&&n==1&&a==1&&b==1)return BAD;
 if(n*2<m*3-12||n*2>m*4+30)return min(best,BAD);
 if(best<=0&&a<2&&b<2)return best;
 static signed char lt[MX+2][NY+2],gt[MX+2][NY+2];
 for(int i=1;i<=m;i++){memset(lt[i]+1,BAD,n);memset(gt[i]+1,BAD,n);}
 for(int x=0;x<=m;x++)for(int y=max(0,3*x/2-6);y<=min(n,2*x+12);y++){
 if(!(x+y)||(x==m&&y==n))continue;
 for(int c=0;c<=(x&&y&&x<m);c++){
 int u=m-x,v=n-y+c;
 auto [l,w,k]=rules[a][x][y][c];if(w<0)continue;
 auto [z,p,g]=rules[b][u][v][c];if(p<0)continue;
 int h=G[x][y][l][p]+G[u][v][w][z]-c-k-g;
 if(h>=best||h>=7)continue;
 if(r||t)best=min(best,h+1);
 if(x&&y<n&&h<lt[x][y+1])lt[x][y+1]=h;
 if(u&&y>c&&h<gt[x+1][y-c])gt[x+1][y-c]=h;
 }}
 if(best<=0&&a<2&&b<2)return best;
 for(int i=m;i>=1;i--)for(int j=1;j<=n;j++){
 if(i<m)lt[i][j]=min(lt[i][j],lt[i+1][j]);
 if(j>1)lt[i][j]=min(lt[i][j],lt[i][j-1]);}
 int res=-100;
 for(int i=1;i<=m;i++)for(int j=n;j>=1;j--){
 if(i>1)gt[i][j]=min(gt[i][j],gt[i-1][j]);
 if(j<n)gt[i][j]=min(gt[i][j],gt[i][j+1]);
 if((i>=r&&j<=s)||(i<=m+1-t&&j>n-f))continue;
 int h=min(lt[i][j],gt[i][j]);
 if(a<2&&i<=5&&j<=8&&indexer[a][i][j]>=0)h=min<int>(h,G[m][n][indexer[a][i][j]][b]);
 if(b<2&&m+1-i<=5&&n+1-j<=8&&indexer[b][m+1-i][n+1-j]>=0)h=min<int>(h,G[m][n][a][indexer[b][m+1-i][n+1-j]]);
 if(h>res&&a<2)h=late(m,n,a,b,i,j,h,res);
 if(h>res&&b<2)h=late(m,n,b,a,m+1-i,n+1-j,h,res);
 res=max(res,h);
 if(res>=best)return best;
 }
 if(res==-100)return m+n-1-(r>0)-(t>0); return min(best,res);
}
void init2(int mode){
 labels(mode);memset(G,BAD,sizeof(G));
 for(int z=0;z<ns;z++)for(int x=0;x<=MX;x++)for(int y=0;y<=NY;y++)for(int c=0;c<2;c++)rules[z][x][y][c]=cut(z,x,y,c);
 ifstream("more.bin",ios::binary).read((char*)D,sizeof(D));
}
#ifndef PERIODIC_SEARCH
int main(int argc,char**argv){
 int mode=atoi(argv[1]),maxm=atoi(argv[2]);init2(mode);
 for(int m=0;m<=maxm;m++){
 for(int n=0;n<=min(NY,2*m+25);n++){
 for(int a=ns-1;a>=0;a--)for(int b=ns-1;b>=a;b--){
 int z=eval2(m,n,a,b);G[m][n][a][b]=G[m][n][b][a]=z>10?BAD:z;
 }}
 cout<<m<<" ";
 for(int a=0;a<min(4,ns);a++){
 for(int d=0;d<=3;d++){
 int n=NY;while(n>0&&G[m][n][a][0]>d)n--;cout<<n<<" ";}cout<<" / ";}
 cout<<endl;
 }
 ofstream(argv[3],ios::binary).write((char*)G,sizeof(G));
}
#endif
