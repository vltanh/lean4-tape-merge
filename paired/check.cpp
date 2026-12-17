// C++17 certificate reader. No search code, floating point or external solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
using namespace std;
using Byte=int8_t;
constexpr int absent=90, M=55,N=135,L=46,X=27,Y=52,I=17,J=29;
Byte B[M+1][N+1][L][L], S[X+1][Y+1][2][2][2*I*J+1];
struct Edge {int a,r,s,h,x,y,c;};
Edge E[L];
int T[L][L][7][8];
[[noreturn]] void error(int line,int m=0,int n=0,int a=0,int b=0,int i=0,int j=0,int d=0){
    cerr<<"FAIL line "<<line<<" m n a b i j d = "<<m<<' '<<n<<' '<<a<<' '<<b<<' '<<i<<' '<<j<<' '<<d<<'\n';
    exit(1);
}
#define REQUIRE(e) do{ if(!(e)) error(__LINE__); }while(false)
int id(int r,int s,int g){return 1+2*((r-1)*J+s-1)+g;}
int reflect(int a,int r,int s){
    for(int v=0;v<L;++v) if(E[v].a==a && E[v].r==r && E[v].s==s)return v;
    return -1;
}
void load(){
    REQUIRE(ifstream("base.dat",ios::binary).read((char*)B,sizeof B));
    REQUIRE(ifstream("small.dat",ios::binary).read((char*)S,sizeof S));
    ifstream in("table.txt");
    for(auto &e:E){
        REQUIRE(in>>e.a>>e.r>>e.s>>e.h>>e.x>>e.y>>e.c);
        REQUIRE(e.a>=0&&e.a<=1 && e.r>=0&&e.r<=5 && e.s>=0&&e.s<=8);
        REQUIRE((e.r==0)==(e.s==0) && e.h>=-1 && e.h<=1);
    }
    for(int a=0;a<L;++a){
        REQUIRE(reflect(E[a].a,E[a].r,E[a].s)==a);
        if(a<2)REQUIRE(E[a].a==a&&!E[a].r&&E[a].h==0);
        for(int b=0;b<L;++b)
        for(int d=E[a].h+E[b].h;d<=4;++d)
        for(int &t:T[a][b][d+2]){ REQUIRE(in>>t); REQUIRE(t>=-20&&t<=45); }
    }
}
struct Rows {
    int low[M+2],high[M+2];
    Rows(int m,int n){fill_n(low,m+2,0);fill_n(high,m+2,n);}
    void cross(int x,int y,int c){
        high[x]=min(high[x],y);
        low[x+1]=max(low[x+1],y-c);
    }
    void finish(int m){
        for(int i=1;i<=m;++i)low[i]=max(low[i],low[i-1]);
        for(int i=m;i;--i)high[i]=min(high[i],high[i+1]);
    }
};
bool feasible(int m,int n,int a,int b){
    if(!m&&!n)return false;
    if(!m)return true;
    if(!n)return !a&&!b;
    return n>=a+b;
}
// Verify an ordinary or singly constrained local entry, using only smaller states
// and the two signs of a public comparison at the same size.
void small(int m,int n,int a,int b,int r,int s,int g,int d){
    REQUIRE(feasible(m,n,a,b) && d>=0);
    if(r)REQUIRE(!(a && s==1 && !g) && !(b && s==n && g));
    if(m+n-1<=d)return;
    Rows rows(m,n);
    for(int x=0;x<=m;++x)for(int y=0;y<=n;++y){
        if(!(x+y)||(x==m&&y==n))continue;
        for(int c=0;c<=(x&&y&&x<m);++c){
            int u=m-x,v=n-y+c,z=0,w=0;
            if(r){
                if(r<=x&&s>y){if(g)continue;}
                else if(r>x&&s<=y-c){if(!g)continue;}
                else if(r<=x)z=id(r,s,g);
                else w=id(r-x,s-y+c,g);
            }
            int h=S[x][y][a][c][z]+S[u][v][c][b][w]-c;
            if(r && h<d)return; // voluntary cut
            if(h<=d)rows.cross(x,y,c);
        }
    }
    rows.finish(m);
    for(int i=1;i<=m;++i)for(int j=rows.low[i]+1;j<=rows.high[i];++j){
        if(r && (g?(i>=r&&j<=s):(i<=r&&j>=s)))continue;
        if(!r){
            bool ok=false;
            for(int k=0;k<=1;++k){
                int p=k?m+1-i:i, q=k?n+1-j:j;
                if(p>I||q>J)continue;
                for(int t=0;t<2;++t)if(S[m][n][k?b:a][k?a:b][id(p,q,t)]<=d+1)ok=true;
            }
            if(ok)continue;
        }
        error(__LINE__,m,n,a,b,i,j,d);
    }
}
void local_table(){
    long count=0;
    for(int m=0;m<=X;++m)for(int n=0;n<=Y;++n)
    for(int a=0;a<2;++a)for(int b=0;b<2;++b){
        auto &s=S[m][n][a][b];
        if(s[0]!=absent){small(m,n,a,b,0,0,0,s[0]);++count;}
        for(int i=1;i<=min(I,m);++i)for(int j=1;j<=min(J,n);++j)
        for(int g=0;g<2;++g){
            int d=s[id(i,j,g)];
            if(d!=absent){small(m,n,a,b,i,j,g,d);++count;}
        }
    }
    cout<<"Local entries checked "<<count<<endl;
}
// Inward-facing coordinates. The public relation at either end is >.
struct Part{int near,far,removed;};
Part parts[L][M+1][N+1][2];
void transitions(){
    for(int a=0;a<L;++a)for(int x=0;x<=M;++x)
    for(int y=0;y<=N;++y)for(int c=0;c<2;++c){
        auto &v=E[a]; auto &p=parts[a][x][y][c];
        if(!v.r||(v.r<=x&&v.s<=y))p={a,c,0};
        else if(v.r<=x)p={-1,-1,0};
        else if(v.s<=y-c)p={v.a,c,1};
        else p={v.a,reflect(c,v.r-x,v.s-y+c),0};
    }
}
bool delay(int m,int n,int a,int b,int i,int j,int d){
    if(a>=2 || i>I || j>J)return false;
    int z=reflect(a,i,j);
    if(z>=0&&B[m][n][z][b]<=d)return true;
    for(int x=i;x<=min(m,X);++x)for(int y=j;y<=min(n,Y);++y)
    for(int c=0;c<=(x<m);++c){
        if(x==m && y==n)continue;
        int v=B[m-x][n-y+c][c][b];
        const Byte *p=&S[x][y][a][c][id(i,j,0)];
        if(min(p[0],p[1])+v-c<=d)return true;
    }
    return false;
}
void base(int m,int n,int a,int b,int d){
    auto &l=E[a],&r=E[b];
    int rho=(a>=2)+(b>=2);
    REQUIRE(d>=-rho && feasible(m,n,l.a,r.a));
    REQUIRE(m>=l.r+r.r&&n>=l.s+r.s);
    REQUIRE(!(l.r&&r.a&&l.s==n) && !(r.r&&l.a&&r.s==n));
    if(d+rho>=m+n-1)return;
    if(m<=X&&n<=Y){
        if(!rho&&S[m][n][a][b][0]<=d)return;
        if(a>=2&&b<2&&S[m][n][l.a][b][id(l.r,l.s,1)]<=d+1)return;
        if(b>=2&&a<2&&S[m][n][r.a][a][id(r.r,r.s,1)]<=d+1)return;
    }
    Rows rows(m,n);
    for(int x=0;x<=m;++x)
    for(int y=(rho?max(0,3*x/2-6):0);y<=(rho?min(n,2*x+12):n);++y){
        if(!(x+y)||(x==m&&y==n))continue;
        for(int c=0;c<=(x&&y&&x<m);++c){
            int u=m-x,v=n-y+c;
            auto p=parts[a][x][y][c],q=parts[b][u][v][c];
            if(p.far<0||q.far<0)continue;
            int h=B[x][y][p.near][q.far]+B[u][v][p.far][q.near]-p.removed-q.removed-c;
            if(h<d)return;
            if(h<=d)rows.cross(x,y,c);
        }
    }
    rows.finish(m);
    for(int i=1;i<=m;++i)for(int j=rows.low[i]+1;j<=rows.high[i];++j){
        if((i>=l.r&&j<=l.s)||(m+1-i>=r.r&&n+1-j<=r.s))continue;
        if(delay(m,n,a,b,i,j,d)||delay(m,n,b,a,m+1-i,n+1-j,d))continue;
        error(__LINE__,m,n,a,b,i,j,d);
    }
}
void base_table(){
    long count=0;
    for(int m=0;m<=M;++m)for(int n=0;n<=N;++n)
    for(int a=0;a<L;++a)for(int b=a;b<L;++b){
        int d=B[m][n][a][b];
        REQUIRE(d==B[m][n][b][a]);
        if(d!=absent){base(m,n,a,b,d);count+=1+(a!=b);}
    }
    cout<<"Boundary-state entries checked "<<count<<endl;
}
int reserve(int a){
    auto &z=E[a];return max(0,z.y-z.c-z.x);
}
int cap(int a,int b,int m,int d){
    if(d<E[a].h+E[b].h)return -1000;
    return 13*(m/8)+T[a][b][min(d,4)+2][m%8];
}
// A cut with a known comparison at the left end. The right label stays
// on the suffix. One extra unit is required for a voluntary cut.
bool cut_ok(int m,int n,int a,int b,int d,int x,int y,int c,bool big,bool voluntary){
    if(!(x+y)||(c&&(!x||!y)))return false;
    auto p=parts[a][x][y][c];
    if(p.far<0)return false;
    if(big){
        REQUIRE(x>=26 && y>=x+reserve(p.near) && p.far==c);
        for(int h=E[p.near].h;h<=4;++h)
            if(y<=cap(p.near,c,x,h) &&
               n-y+c<=cap(c,b,m-x,d+c+p.removed-h-int(voluntary)))return true;
        return false;
    }
    return n-y+c<=cap(p.far,b,m-x,d+c+p.removed-B[x][y][p.near][c]-int(voluntary));
}
bool delayed_ok(int m,int n,int a,int b,int d,int i,int j){
    if(a>=2 || i>I || j>J)return false;
    int z=reflect(a,i,j);
    if(z>=0 && n<=cap(z,b,m,d))return true;
    for(int x=i;x<=X;++x)for(int y=j;y<=Y;++y)for(int c=0;c<=1;++c){
        if(y-c-x>25)continue;
        const auto *v=&S[x][y][a][c][id(i,j,0)];
        if(n-y+c<=cap(c,b,m-x,d+c-min(v[0],v[1])))return true;
    }
    return false;
}
long rows_checked=0,free_cases=0,base_cases=0;
void periodic(int m,int a,int b,int d){
    int n=cap(a,b,m,d);
    if(E[a].r)for(int x=0;x<=8;++x)for(int y=0;y<=15;++y)
    for(int c=0;c<=1;++c)if(cut_ok(m,n,a,b,d,x,y,c,false,true)){
        ++free_cases; return;
    }
    for(int i=1;i<=35;++i){
        ++rows_checked;
        int lo=i>=E[a].r?E[a].s:0,hi=1000;
        for(int x=max(0,i-2);x<=i+2;++x)
        for(int y=max(0,13*i/8-6);y<=13*i/8+6;++y)
        for(int c=0;c<=1;++c){
            if(x<i?y-c<=lo:y>=hi)continue;
            if(!cut_ok(m,n,a,b,d,x,y,c,i>27,false))continue;
            if(x<i)lo=y-c;
            else hi=y;
        }
        REQUIRE(hi<1000);
        for(int j=lo+1;j<=hi;++j)if(!delayed_ok(m,n,a,b,d,i,j))error(__LINE__,m,n,a,b,i,j,d);
    }
}
// Equal-size starting point for the immediate game alone.
void diagonal(){
    static int D[21][21][2][2];
    for(int m=0;m<=20;++m)for(int n=0;n<=20;++n)
    for(int a=0;a<=1;++a)for(int b=0;b<=1;++b){
        int &v=D[m][n][a][b];v=absent;
        if(!feasible(m,n,a,b))continue;
        v=m+n-1;
        if(!m||!n)continue;
        for(int d=0;d<v;++d){
            Rows rows(m,n);
            for(int x=0;x<=m;++x)for(int y=0;y<=n;++y)
            for(int c=0;c<=(x&&y&&x<m);++c)
                if(x+y && (x!=m||y!=n) && D[x][y][a][c]+D[m-x][n-y+c][c][b]<=d+c)rows.cross(x,y,c);
            rows.finish(m);bool ok=true;
            for(int i=1;i<=m;++i)if(rows.low[i]<rows.high[i])ok=false;
            if(ok)v=d;
        }
    }
    REQUIRE(D[20][20][1][1]==0);
}
void proof(){
    diagonal();
    for(int m=1;m<=25;++m){
        int nmax=(13*m+6)/8-(m==7||m==9||m==10||m==12||m==15);
        REQUIRE(nmax>=13*m/8);
        for(int n=m;n<=nmax;++n)REQUIRE(B[m][n][0][0]==0);
    }
    for(int m=18;m<=50;++m)for(int n=m;n<8*m/5;++n)
    for(int a=0;a<2;++a)for(int b=0;b<2;++b) REQUIRE(B[m][n][a][b]==0);
    for(int i=1;i<=27;++i)for(int y=i;y<=max(i,8*i/5-3);++y)
    for(int a=0;a<=1;++a) REQUIRE(!B[i][y][a][0]&&!B[i-1][y][a][0]);
    for(int i=0;i<L;++i){
        auto [a,r,s,h,x,y,c]=E[i];
        if(i<2){REQUIRE(!(x||y||c));continue;}
        REQUIRE(x>=0&&x<r && y>=1&&y<=11 && (c==0||(c==1&&x>0))&&y-c>=s);
        REQUIRE(B[x][y][a][c]-c<=h);
        REQUIRE(reserve(i)<=4 && 5*(y-c)-8*x>=5*reserve(i)-17);
    }
    for(int a=0;a<L;++a)for(int b=0;b<L;++b)
    for(int d=E[a].h+E[b].h;d<=4;++d){
        for(int m=26;m<=55;++m){
            int nmax=cap(a,b,m,d);
            REQUIRE(nmax<=N);
            for(int n=max(m+reserve(a)+reserve(b),8*m/5-7);n<=nmax;++n){
                if(B[m][n][a][b]>d)error(__LINE__,m,n,a,b,0,0,d);
                ++base_cases;
            }
        }
        for(int m=26;m<=33;++m){
            REQUIRE(cap(a,b,m,d)==cap(b,a,m,d));
            if(a<2&&b<2&&!d)REQUIRE(cap(a,b,m,d)>=8*m/5-1);
            REQUIRE(cap(0,0,m,0)==(13*m+6)/8);
        }
        for(int m=112;m<120;++m)periodic(m,a,b,d);
    }
    cout<<"Induction base inequalities "<<base_cases<<"\nVoluntary cases "<<free_cases
        <<"\nPeriodic query rows "<<rows_checked<<endl;
}
int main(){
    load();local_table();transitions();base_table();proof();
    cout<<"PASS"<<endl;
    return 0;
}
