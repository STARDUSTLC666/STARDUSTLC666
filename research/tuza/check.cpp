// STARDUST, Tuza page avoidance research, 2026-12-26. GNU C++17.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n;
U e(int i,int j){if(i<j)swap(i,j);return 1ULL<<(i*(i-1)/2+j);}
vector<U> ms[6], inc,tri;
int pc(U a){return __builtin_popcountll(a);}
// Enumerate matchings of the complete graph, leaving vertices unmatched if needed.
void mat(int u,int p,U m,int k){
    if(p==n){ms[k].push_back(m);return;}
    mat(u,p+1,m,k);
    if(!(u>>p&1))for(int j=p+1;j<n;j++)if(!(u>>j&1))mat(u|1<<j,p+1,m|e(p,j),k+1);
}
void setup(){
    for(auto&v:ms)v.clear();
    inc.clear();tri.clear();mat(0,0,0,0);
    // inc[I] contains all edges incident to at least one vertex of I.
    for(int I=0;I<(1<<n);I++){
        U mask=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((I>>i&1)||(I>>j&1))mask|=e(i,j);inc.push_back(mask);
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)tri.push_back(e(i,j)|e(j,k)|e(i,k));
}
// Sort by degree and minimize the mask over permutations within degree classes.
U canon(U g){
    int a[10]={},p[10]={},d=0;
    for(int i=0;i<n;i++)a[i]=pc(g&inc[1<<i]);
    iota(p,p+n,0);sort(p,p+n,[&](int i,int j){return make_pair(a[i],i)<make_pair(a[j],j);});
    U lo=~U(0);
    do{
        U h=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g&e(p[i],p[j]))h|=e(i,j);
        lo=min(lo,h);
        d=0;
        while(d<n){
            int b=d++;while(d<n&&a[p[b]]==a[p[d]])d++;
            if(next_permutation(p+b,p+d))break;
            if(d==n)return lo;
        }
    }while(true);
}

int full;
int endpoints(U mask){
    int a=0;
    for(int i=0;i<n;i++)if(inc[1<<i]&mask)a|=1<<i;
    return a;
}
int adj(U g,int i){
    int a=0;
    for(int j=0;j<n;j++)if(i!=j && (e(i,j)&g))a|=1<<j;
    return a;
}
bool cover(U f,int k){
    if(!f)return true;
    if(!k)return false;
    // Branch on either endpoint of the least edge.
    for(int z=endpoints(f&-f);z;z&=z-1)if(cover(f&~inc[z&-z],k-1))return true;
    return false;
}
vector<U> triangles,matchings[5];
void prepare(U g){
    for(int r=0;r<=4;r++){
        matchings[r].clear();
        for(U m:ms[r])if(!(m&~g))matchings[r].push_back(m);
    }
    triangles.clear();
    for(U t:tri)if(!(t&~g))triangles.push_back(t);
}

U witness[40];
bool pack(U g,int k){
 if(!k)return true;
 if(pc(g)<3*k)return false;
 int d[40]={};U live=0;
 for(U t:triangles)if(!(t&~g)){
    live|=t;for(U b=t;b;b&=b-1)++d[__builtin_ctzll(b)];
 }
 if(pc(live)<3*k)return false;
 U f=live&-live;
 for(U b=live;b;b&=b-1)if(d[__builtin_ctzll(b)]<d[__builtin_ctzll(f)])f=b&-b;
 for(U t:triangles)if((t&f)&&!(t&~g)&&pack(live^t,k-1)){witness[k]=t;return true;}
 return pack(live^f,k);
}
bool local(U g){
 for(int v=0;v<n;v++){
    int X=adj(g,v);
    U h=g&~inc[full^X];
    if(endpoints(h)!=X)return false;
    for(int j=1;j<=pc(X)/2;j++)
       for(U M:matchings[j])if(!(M&~h)&&cover((h^M)&inc[endpoints(M)],j-1))return false;
 }
 return true;
}
long long total,good,bad,tests,cuts;
bool check_cut(U g){
 vector<pair<int,int>> choices;
 for(int X=0;X<(1<<n);X+=2){
    int c=pc(g&~(inc[X]&inc[full^X]));
    choices.emplace_back(c,X);
 }
 sort(choices.begin(),choices.end());
 vector<vector<U>> groups(full+1);
 for(int j=n/2;j>=0;j--)for(U M:matchings[j])groups[endpoints(M)].push_back(M);
 int lower[512]={},upper[512];fill(upper,upper+512,40);
 for(auto [cost,X]:choices){
    ++cuts;
    U across=g&inc[X]&inc[full^X];
    bool ok=true;
    int want=(cost+1)/2;
    for(int S=full;S>=0;S--){
       if(groups[S].empty()||lower[S]>=want)continue;
       if(pc(S)!=2 && pc(S&X)!=pc(S&~X))continue;
       bool occurs=pc(S)==2;
       for(U M:groups[S])if(!(M&~across)){occurs=true;break;}
       if(!occurs)continue;
       ++tests;
       if(upper[S]>=want){
          for(U M:groups[S])if(pack(g^M,want)){
             // Directly recheck the packing selected for this endpoint set.
             U used=M;
             assert(!(M&~g)&&endpoints(M)==S&&pc(S)==2*pc(M));
             for(int i=1;i<=want;i++){
                U t=witness[i];
                assert(pc(t)==3&&pc(endpoints(t))==3&&!(t&~g)&&!(t&used));
                used|=t;
             }
             lower[S]=want;break;
          }
       }
       if(lower[S]<want){
          upper[S]=want-1;
          ok=false;break;
       }
    }
    if(ok)return true;
 }
 return false;
}
void solve(U g){
 ++total;prepare(g);
 if(!local(g))return;
 ++good;
 if(!check_cut(g)){++bad;cout<<"unresolved "<<n<<" "<<g<<endl;}
}
int main(){
 set<U> prior={0};
 for(n=2;n<=9;n++){
    setup();full=(1<<n)-1;
    set<U> next;
    for(U old:prior)for(int X=0;X<1<<(n-1);X++){
       int a=pc(X);
       if(a<4-(9-n))continue;
       U g=old|(U(X)<<((n-1)*(n-2)/2));
       bool ok=true;
       for(int j=0;j<n-1;j++)if(pc(g&inc[1<<j])<a){ok=false;break;}
       if(!ok)continue;
       next.insert(canon(g));
    }
    prior.swap(next);
    total=good=bad=tests=cuts=0;
    if(n>=5)for(U g:prior){
       if(pc(g&inc[1])<4)continue;
       solve(g);
    }
    assert(!bad);
    cout<<"n "<<n<<" generated "<<prior.size()<<" mindeg4 "<<total<<" local "<<good<<" cases "<<tests<<" cuts "<<cuts<<" bad "<<bad<<endl;
 }
}
