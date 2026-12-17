// Second implementation for the supplied files. This one works in scores,
// keeps answers in global coordinates, and marks covered query cells by bits.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
using namespace std;
#define CHECK(e) do{if(!(e)){cerr<<"Audit failed at "<<__LINE__<<endl;exit(2);}}while(false)
using Z=int8_t;
Z local[28][53][2][2][987],boundary[56][136][46][46];
int H[46][46][7][8],code[2][6][9];
constexpr int none=-3000;
struct Label{int side,i,j,minimum,x,y,c;} label[46];
struct Fact{int i,j,less;};
struct Problem{
    int m,n,a,b;
    Fact gt,lt;
    int pending()const{return (gt.i!=0)+(lt.i!=0);}
    int request(int d)const{return m+n-1-d-pending();}
    bool feasible()const{
        if(!m||!n)return (m+n)>0 && !pending() && (n||(!a&&!b));
        if(a+b>n)return false;
        if(gt.i && (gt.i>m||gt.j<1||gt.j>n-b))return false;
        if(lt.i && (lt.i>m||lt.j<=a||lt.j>n))return false;
        return !(lt.i && gt.i && (gt.i>=lt.i || gt.j>=lt.j));
    }
};
Problem make_problem(int m,int n,int a,int b){
    Label l=label[a],r=label[b];
    return {m,n,l.side,r.side,{l.i,l.j,0},{r.i?m+1-r.i:0,r.i?n+1-r.j:0,1}};
}
int entry(int m,int n,int a,int b,Fact f){
    int k=0;
    if(f.i){
        if(f.i>17||f.j>29)return none;
        k=(f.i-1)*58+2*f.j-1+(!f.less);
    }
    int d=local[m][n][a][b][k];
    return d==90?none:m+n-1-d;
}
int local_score(const Problem& p){
    if(p.m>27||p.n>52||p.pending()>1)return none;
    return entry(p.m,p.n,p.a,p.b,p.gt.i?p.gt:p.lt);
}
int endpoint(int a,int i,int j){
    if(i>5||j>8||i<0||j<0)return -1;
    return code[a][i][j];
}
int lower(const Problem& p,bool periodic){
    int a=endpoint(p.a,p.gt.i,p.gt.j);
    int b=p.lt.i?endpoint(p.b,p.m+1-p.lt.i,p.n+1-p.lt.j):p.b;
    if(a<0||b<0)return none;
    if(!periodic){
        if(p.m>55||p.n>135)return none;
        int d=boundary[p.m][p.n][a][b];
        return d==90?none:p.request(d);
    }
    int extra=0;
    for(int z:{a,b})extra+=max(0,label[z].y-label[z].x-label[z].c);
    if(p.m<26||p.n<p.m+extra)return none;
    for(int d=label[a].minimum+label[b].minimum;d<=4;++d)
        if(p.n<=13*(p.m/8)+H[a][b][d+2][p.m%8])return p.request(d);
    return none;
}
// Separate the actual two keys. If they remain together pass their answer
// into the child, adjusting both ranks in the right child.
inline bool route(Fact f,int x,int y,int c,Fact &l,Fact &r){
    if(!f.i)return true;
    if(f.i<=x){
        if(f.j>y)return f.less;
        l=f;
    }else{
        if(f.j<=y-c)return !f.less;
        r={f.i-x,f.j-y+c,f.less};
    }
    return true;
}
bool remember(Problem s,int i,int j,int target,int layer){
    if(layer==0){
        for(int sign=0;sign<2;++sign)
            if(entry(s.m,s.n,s.a,s.b,{i,j,sign})>=target-1)return true;
        return false;
    }
    if(s.gt.i)return false;
    Problem next=s;next.gt={i,j,0};
    if(lower(next,layer==2)>=target-1)return true;
    for(int x=i;x<=min(27,s.m);++x)for(int y=j;y<=min(52,s.n);++y)
    for(int c=0;c<=1;++c){
        if((x==s.m && (y==s.n||c))||(layer==2&&y-c-x>25))continue;
        if(s.lt.i && (s.lt.i<=x||s.lt.j<=y-c))continue;
        Problem t={s.m-x,s.n-y+c,c,s.b,{},{}};
        if(s.lt.i)t.lt={s.lt.i-x,s.lt.j-y+c,1};
        int value=lower(t,layer==2);
        if(value==none)continue;
        for(int sign=0;sign<2;++sign)
            if(entry(x,y,s.a,c,{i,j,sign})+value>=target-1)return true;
    }
    return false;
}
Problem reverse_of(Problem s){
    Problem t={s.m,s.n,s.b,s.a,{},{}};
    if(s.lt.i)t.gt={s.m+1-s.lt.i,s.n+1-s.lt.j,0};
    if(s.gt.i)t.lt={s.m+1-s.gt.i,s.n+1-s.gt.j,1};
    return t;
}
template<int width>void test(Problem s,int target,int layer){
    CHECK(s.feasible());
    if(target<=0)return;
    if(layer==1 && (local_score(s)>=target || local_score(reverse_of(s))>=target))return;
    int m=s.m,n=s.n;
    CHECK(n<width);
    bitset<width> covered[56];
    int last=layer==2?43:m;
    // Direct point coverage. For periodic rows require the same search windows
    // as in the induction. An extra period is checked for the interior.
    for(int x=0;x<=(layer==2?45:m);++x)
    for(int y=0;y<=(layer==2?80:n);++y)
    for(int c=0;c<=1;++c){
        if(!(x+y)||(x==m&&y==n)||(c&&(!x||!y||x==m)))continue;
        Problem l={x,y,s.a,c,{},{}},r={m-x,n-y+c,c,s.b,{},{}};
        if(!route(s.gt,x,y,c,l.gt,r.gt)||!route(s.lt,x,y,c,l.lt,r.lt))continue;
        int v=layer?lower(r,layer==2):local_score(r);
        if(v==none)continue;
        int first=layer==2?max(1,x-2):1;
        int end=layer==2?min(last,x+2):last;
        int value=v+(layer?lower(l,false):local_score(l));
        if(value>=target && (layer!=2||(x<=8&&y<=15)))return;
        if(layer!=2 && value<target-1)continue;
        int large=layer==2?v+lower(l,true):none;
        auto bottom=(bitset<width>().set()>>(width-y+c));
        auto top=bitset<width>().set()<<y;
        for(int i=first;i<=end;++i){
            if(layer==2 && (abs(y-13*i/8)>6 || (i>27?large:value)<target-1))continue;
            covered[i]|=(i<=x?top:bottom);
        }
    }
    for(int i=1;i<=last;++i)for(int j=1;j<=n;++j){
        if(covered[i][j-1])continue;
        if(s.gt.i&&i>=s.gt.i&&j<=s.gt.j)continue;
        if(s.lt.i&&i<=s.lt.i&&j>=s.lt.j)continue;
        if(remember(s,i,j,target,layer))continue;
        if(layer<2 && remember(reverse_of(s),m+1-i,n+1-j,target,layer))continue;
        cerr<<"Uncovered "<<layer<<" "<<m<<" "<<n<<" "<<s.a<<" "<<s.b<<" "<<i<<" "<<j<<" "<<target<<endl;
        exit(1);
    }
}
int main(){
    CHECK(ifstream("base.dat",ios::binary).read((char*)boundary,sizeof boundary));
    CHECK(ifstream("small.dat",ios::binary).read((char*)local,sizeof local));
    ifstream input("table.txt");
    for(auto &p:code)for(auto &r:p)fill_n(r,9,-1);
    for(int a=0;a<46;++a){
        auto &e=label[a];CHECK(input>>e.side>>e.i>>e.j>>e.minimum>>e.x>>e.y>>e.c);
        CHECK(e.side>=0&&e.side<=1&&e.i>=0&&e.i<=5&&e.j>=0&&e.j<=8&&abs(e.minimum)<=1);
        code[e.side][e.i][e.j]=a;
    }
    for(int a=0;a<46;++a)for(int b=0;b<46;++b)
    for(int d=label[a].minimum+label[b].minimum;d<=4;++d)
    for(int &k:H[a][b][d+2])CHECK(input>>k);
    for(int m=0;m<28;++m)for(int n=0;n<53;++n)
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)
    for(int h=0;h<987;++h){
        if(local[m][n][a][b][h]==90)continue;
        Problem s={m,n,a,b,{},{}};
        if(h){
            Fact p={1+(h-1)/58,1+((h-1)/2)%29,h%2};
            if(p.less)s.lt=p;else s.gt=p;
        }
        test<64>(s,local_score(s),0);
    }
    cout<<"Local score checks passed"<<endl;
    for(int m=0;m<=55;++m)for(int n=0;n<136;++n)
    for(int a=0;a<46;++a)for(int b=0;b<46;++b){
        int d=boundary[m][n][a][b];if(d==90)continue;
        Problem s=make_problem(m,n,a,b);
        test<128>(s,s.request(d),1);
    }
    cout<<"Boundary score checks passed in both orientations"<<endl;
    for(int a=0;a<46;++a)for(int b=0;b<46;++b)
    for(int d=label[a].minimum+label[b].minimum;d<=4;++d)for(int m=128;m<136;++m){
        int n=m/8*13+H[a][b][d+2][m%8];
        Problem s=make_problem(m,n,a,b);
        test<256>(s,s.request(d),2);
    }
    cout<<"Periodic score checks passed for rows 1 through 43"<<endl;
}
