// C++17. Prove the short score bounds by splitting or recording an answer.
// All deficits count the full number of comparisons still required.
// Each call has smaller total length or, at equal length, more public facts.
// The value inf means this sufficient test supplies no proof.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
using namespace std;
constexpr int M=29,N=61,R=6,S=10,inf=100;
constexpr int L=(M+1)*(N+1), K=(R+1)*(S+1);
struct Mark {
    int i=0,j=0;
    int code() const {return i*(N+1)+j;}
    int small() const {return i*(S+1)+j;}
    bool ok() const {return i<=R && j<=S;}
};
struct State {int m,n,a,b;Mark l,r;};
int8_t single[M+1][N+1][2][2][L];
int8_t paired[M+1][N+1][2][2][K][K];
int get(State z);
// Route a fact A_i > B_j in coordinates measured from its own end.
// If i > x and j <= y-c, it is already forced by the cut.
bool push(Mark f,int x,int y,int c,Mark &near,Mark &far){
    if(!f.i)return true;
    if(f.i<=x){
        if(f.j>y)return false;
        near=f;
    }else if(f.j>y-c)far={f.i-x,f.j-y+c};
    return true;
}
int derive(State z) {
    auto [m,n,a,b,l,r]=z;
    // There is an admissible word. Score zero is always safe.
    int best=m+n-1;
    if(l.i<=1 && r.i<=1 && l.j+r.j==n)return best;
    int low[M+2][N+2], high[M+2][N+2];
    for(int i=0;i<=m+1;i++)for(int j=0;j<=n+1;j++)low[i][j]=high[i][j]=inf;
    for(int x=0;x<=m;x++)for(int y=0;y<=n;y++){
        if(x+y==0||x+y==m+n)continue;
        for(int c=0;c<=(x&&y&&x<m);c++){
            int u=m-x,v=n-y+c;
            State left{x,y,a,c,{},{}},right{u,v,c,b,{},{}};
            if(!push(l,x,y,c,left.l,right.l)||!push(r,u,v,c,right.r,left.r))continue;
            int h=get(left)-c;
            if(h>=best)continue;
            h+=get(right);
            if(h>=best)continue;
            // Without a fresh question the split costs one extra unit.
            best=min(best,h+1);
            if(best==0)return 0;
            if(x&&y<n)high[x][y+1]=min(high[x][y+1],h);
            if(x<m&&y>c)low[x+1][y-c]=min(low[x+1][y-c],h);
        }
    }
    // Propagate each cut over the rectangle of queries it answers.
    for(int i=m;i>=1;i--)for(int j=1;j<=n;j++)
        high[i][j]=min(high[i][j],min(high[i+1][j],high[i][j-1]));
    int worst=-1;
    for(int i=1;i<=m;i++)for(int j=n;j>=1;j--){
        low[i][j]=min(low[i][j],min(low[i-1][j],low[i][j+1]));
        int k=m+1-i,t=n+1-j;
        if((i>=l.i&&j<=l.j)||(k>=r.i&&t<=r.j))continue;
        // An unused end can hold this answer, leaving the length unchanged.
        int h=min(low[i][j],high[i][j]);
        if(h>max(worst,0)&&!l.i)h=min(h,get({m,n,a,b,{i,j},r})-1);
        if(h>max(worst,0)&&!r.i)h=min(h,get({m,n,a,b,l,{k,t}})-1);
        worst=max(worst,max(0,h));
        if(worst>=best)return best;
    }
    // An empty set of fresh queries certifies no further comparisons.
    return worst<0?m+n-1:worst;
}
int get(State z) {
    auto [m,n,a,b,l,r]=z;
    if(!m&&!n)return inf;
    if(m<l.i+r.i||n<l.j+r.j||(l.i&&b&&l.j==n)||(r.i&&a&&r.j==n))return inf;
    if(!m)return n-1;
    if(n<a+b)return inf;
    if(!n)return m-1;
    // A deliberate restriction on intermediate states saves memory and time.
    if(n<m-2||n>2*m+15)return inf;
    if(l.i&&r.i&&(!l.ok()||!r.ok()))return inf;
    if(!l.i&&r.i)return get({m,n,b,a,r,l});
    if(l.i&&r.i&&l.code()>r.code())return get({m,n,b,a,r,l});
    int8_t &v=r.i?paired[m][n][a][b][l.small()][r.small()]:single[m][n][a][b][l.code()];
    if(v<0)v=derive(z);
    return v;
}
int main(){
    memset(single,-1,sizeof single);
    memset(paired,-1,sizeof paired);
    // Regressions for determined orders and for a fresh comparison.
    if(get({1,1,0,0,{1,1},{}})!=1 ||
       get({2,2,0,0,{1,1},{1,1}})!=3 ||
       get({1,1,0,0,{},{}})!=0)return 2;
    int m,n,a,b,i,j,p,q,d,count=0,fail=0;
    while(cin>>m){
        if(!(cin>>n>>a>>i>>j>>b>>p>>q>>d) ||
           m<0||m>M||n<0||n>N||m+n==0||d<0||d>=m+n ||
           a<0||a>1||b<0||b>1||i<0||j<0||p<0||q<0 ||
           i>m||p>m||j>n||q>n||(i==0)!=(j==0)||(p==0)!=(q==0))return 2;
        int h=get({m,n,a,b,{i,j},{p,q}});
        if(h>d){
            cerr<<"Failed at input "<<count+1<<" with deficit "<<h<<", need "<<d<<'\n';
            fail++;
        }
        count++;
    }
    cout<<count<<" bounds, "<<fail<<" failures\n";
    return !cin.eof()||count!=898||fail!=0;
}
