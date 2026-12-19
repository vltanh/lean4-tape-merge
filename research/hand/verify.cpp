// Run from paired/ after check.cpp has certified base.dat, small.dat,
// the endpoint removal rules, the diagonal seed and low-interval seeds.
// The extension reads no periodic offsets.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;

constexpr int labels=46, infinity=100000;
constexpr int active[]={0,1,2,3,5,6,8,11,13,16,19,24,30,32,35,36};
int8_t base[56][136][labels][labels], small[28][53][2][2][987];
struct End {int bit,r,s,h,x,y,c;};
End e[labels];
int code[2][6][9], weights[labels][labels][10];
bool used[labels];
int a,b,d,queries,centers,voluntary,base_tests,local_answers,delays;
[[noreturn]] void fail(int line,int m=0,int n=0){
    cerr<<"Failure on line "<<line<<" with labels "<<a<<","<<b<<" budget "<<d
        <<" at "<<m<<","<<n<<"\n";
    exit(1);
}
#define CHECK(v) do { if(!(v)) fail(__LINE__); } while(false)
int reserve(int l){auto p=e[l];return max(0,p.y-p.c-p.x);}
int W(int l,int r,int h){
    if(l<0||r<0||!used[l]||!used[r]||h<e[l].h+e[r].h)return -infinity;
    return weights[l][r][min(h,7)+2];
}
void read_files(bool derive){
    CHECK(ifstream("base.dat",ios::binary).read((char*)base,sizeof base));
    CHECK(ifstream("small.dat",ios::binary).read((char*)small,sizeof small));
    ifstream t("table.txt"), f("../hand/weights.txt");
    for(auto &v:code)for(auto &r:v)fill_n(r,9,-1);
    for(int i=0;i<labels;i++){
        auto &p=e[i];
        CHECK(t>>p.bit>>p.r>>p.s>>p.h>>p.x>>p.y>>p.c);
        CHECK(p.bit>=0&&p.bit<2&&p.r>=0&&p.r<=5&&p.s>=0&&p.s<=8&&abs(p.h)<=1);
        CHECK(code[p.bit][p.r][p.s]==-1);
        code[p.bit][p.r][p.s]=i;
    }
    for(int l:active)used[l]=true;
    if(derive)return;
    for(int l:active)for(int r:active)if(l<=r){
        int i,j,h;
        CHECK(f>>i>>j>>h);
        CHECK(i==l&&j==r&&h==e[l].h+e[r].h);
        for(int k=h;k<=7;k++){
            int v;
            CHECK(f>>v);
            CHECK(-60<=v&&v<=400);
            weights[l][r][k+2]=weights[r][l][k+2]=v;
        }
    }
    string extra;
    CHECK(!(f>>extra));
}
// A known left comparison falls in the prefix, in the suffix, or across
// the cut. The right endpoint is always internal to the suffix.
bool cut(int x,int y,int c,int extra){
    if(x+y==0||(c&&(x==0||y==0)))return false;
    auto p=e[a];
    int l=a,r=c,credit=0;
    if(p.r>x){
        l=p.bit;
        if(p.s<=y-c)credit=1;
        else r=code[c][p.r-x][p.s-y+c];
    }else if(p.s>y)return false;
    int h=base[x][y][l][c];
    if(h==90)return false;
    return W(a,b,d)+31*x-19*(y-c)<=W(r,b,d+c+credit-h-extra);
}
bool pre_split(){
    if(!e[a].r)return false;
    for(int x=0;x<=8;x++)for(int y=0;y<=15;y++)for(int c=0;c<=1;c++)
        if(cut(x,y,c,1))return true;
    return false;
}
bool answer(int i,int j){
    if(a>=2||i>17||j>29)return false;
    if(i<=5&&j<=8&&W(a,b,d)<=W(code[a][i][j],b,d)){
        ++delays;
        return true;
    }
    for(int x=i;x<=27;x++)for(int y=j;y<=52;y++)for(int c=0;c<=1;c++){
        if(y-c-x>25)continue;
        int k=1+2*((i-1)*29+j-1);
        int h=min(small[x][y][a][c][k],small[x][y][a][c][k+1]);
        if(h!=90&&W(a,b,d)+31*x-19*(y-c)<=W(c,b,d+c-h)){
            ++local_answers;
            return true;
        }
    }
    return false;
}
bool boundary(){
    for(int i=1;i<=27;++i){
        ++queries;
        int hi=infinity,lo=i>=e[a].r?e[a].s:0;
        for(int x=max(0,i-2);x<=i+2;x++)
        for(int y=max(0,31*i/19-6);y<=31*i/19+6;y++)
        for(int c=0;c<=1;c++){
            if(!cut(x,y,c,0))continue;
            if(x>=i)hi=min(hi,y);
            else lo=max(lo,y-c);
        }
        if(hi==infinity)return false;
        for(int j=lo+1;j<=hi;++j)if(!answer(i,j))return false;
    }
    return true;
}
// Numerical hypotheses of the two-cut lemma. No representative rows,
// choices of m or n, or residue classes occur here.
bool interior(){
    int left=infinity,right=-infinity;
    for(int h=e[a].h;h<=7;++h){
        int l=max(-114,W(a,b,d)+19-W(1,b,d+1-h));
        int u=min(171,W(a,1,h));
        if(u-l>=18){
            left=min(left,l);
            right=max(right,u);
        }
    }
    ++centers;
    return right-left>=68;
}
void induction(){
    for(int i:active)for(int j:active)for(int k=e[i].h+e[j].h;k<=7;k++){
        a=i;b=j;d=k;
        if(a<2&&b<2&&d==0)CHECK(W(a,b,d)>=-14);
        for(int m=26;m<=55;m++){
            int top=(31*m+W(a,b,d))/19;
            CHECK(top<=135);
            for(int n=max(m+reserve(a)+reserve(b),8*m/5-7);n<=top;n++){
                if(base[m][n][a][b]>d)fail(__LINE__,m,n);
                ++base_tests;
            }
        }
        CHECK(interior());
        bool ok=pre_split();
        swap(a,b);ok=ok||pre_split();swap(a,b);
        if(ok)++voluntary;
        else CHECK(boundary());
    }
}
void conclusions(){
    const int free_row[]={11,64,116,163,207,249,287,318};
    const int marked_row[]={-2,52,104,152,197,242,280,307};
    for(int k=0;k<=7;k++){
        CHECK(W(0,0,k)==free_row[k]&&W(1,0,k)==marked_row[k]);
        CHECK(free_row[k]>=11+347*k/8);
        if(k)CHECK(marked_row[k]>=4+347*k/8);
    }
    for(int m=1;m<26;m++)for(int n=m;36*n<=77*m;n++){
        int E=19*n-31*m;
        int endpoint=(31*m+11)/19-(m==7||m==9||m==12||m==15)+(m==2||m==18||m==21);
        CHECK(endpoint>=31*m/19);
        if(n<=endpoint)CHECK(base[m][n][0][0]==0);
        int cost=max(0,(8*(E-11)+346)/347);
        if(E>11)CHECK(base[m][n][0][0]<=cost);
        CHECK(base[m][n][0][0]<=max(0,(8*(E-5)+346)/347));
    }
    CHECK(base[30][64][0][1]<=6&&base[37][80][0][1]<=8&&base[36][78][1][1]<=8);
    for(int u=1;u<=25;u++)for(int v=u;36*v<=77*u+42;v++){
        int excess=19*v-31*u;
        if(excess<=91)CHECK(base[u][v][1][0]<=2);
        if(36*v>77*u+5)continue;
        for(int k=1;k<=7;k++)
            if(excess<=4+347*k/8)CHECK(base[u][v][1][0]<=k);
    }
}
// Optional reconstruction. Start at the finite upper endpoints and lower
// failing entries. The proof needs any passing array, regardless of origin.
void derive_weights(){
    for(int i:active)for(int j:active)for(int k=e[i].h+e[j].h;k<=7;k++){
        int v=19*(3*k+12);
        for(int m=26;m<=55;m++){
            int n=3*m/2;
            while(n<=135&&base[m][n][i][j]<=k)++n;
            v=min(v,19*n-31*m-1);
        }
        weights[i][j][k+2]=v;
    }
    bool changed;
    do{
        changed=false;
        for(int i:active)for(int j:active)if(i<=j)
        for(int k=e[i].h+e[j].h;k<=7;k++){
            a=i;b=j;d=k;
            for(;;){
                bool tight=interior(),free_cut=pre_split();
                swap(a,b);
                tight=tight&&interior();
                free_cut=free_cut||pre_split();
                bool ok=free_cut||boundary();
                swap(a,b);
                if(tight&&ok&&(free_cut||boundary()))break;
                int v=W(a,b,d)-1;
                CHECK(v>=-60);
                weights[a][b][d+2]=weights[b][a][d+2]=v;
                changed=true;
            }
        }
    }while(changed);
    for(int i:active)for(int j:active)if(i<=j){
        int h=e[i].h+e[j].h;
        cout<<i<<" "<<j<<" "<<h;
        for(int k=h;k<=7;k++)cout<<" "<<W(i,j,k);
        cout<<"\n";
    }
}
int main(int argc,char**argv){
    bool derive=argc==2&&string(argv[1])=="--derive";
    CHECK(argc==1||derive);
    read_files(derive);
    if(derive){derive_weights();return 0;}
    induction();
    conclusions();
    cout<<base_tests<<" initial inequalities\n"<<centers<<" two-cut tests\n"
        <<voluntary<<" ordered states with a voluntary cut\n"
        <<queries<<" short rows\n"<<delays<<" retained answers\n"
        <<local_answers<<" local answers\nPASS\n";
}
