#ifdef NDEBUG
#error This checker requires enabled assertions.
#endif
// Exact check of the clipped residual inequality. Every elimination uses integers.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using I=__int128;
const int M=12;
I mul(I a,I b) { I c;if(__builtin_mul_overflow(a,b,&c))abort();return c;}
I sub(I a,I b) { I c;if(__builtin_sub_overflow(a,b,&c))abort();return c;}
int pc(int a){return __builtin_popcount(a);}
ofstream points;
struct Counts{
    int n=0;
    long long input=0,prime=0,full=0,test=0,pd=0,feas=0,bound=0;
    double low=100,low2=100;long long neg=0,inner=0;
    void output(){
        if(n)cout<<n<<" "<<input<<" "<<prime<<" "<<full<<" "<<test<<" "<<pd<<" "<<feas<<" "<<bound<<" "<<low<<" "<<low2<<" "<<neg<<" "<<inner<<endl;
    }
};
struct Graph{
    int n,all,a[M],b[M],u[M];
    bool read(istream& f){
        if(!(f>>n))return false;
        assert(n<=M&&n>0);all=(1<<n)-1;
        fill(b,b+n,0);
        for(int i=0;i<n;i++){
            f>>a[i];assert(f&&!(a[i]>>n)&&a[i]>=0&&!(a[i]>>i&1));
            for(int j=0;j<n;j++)if(a[i]>>j&1)b[j]|=1<<i;
        }
        for(int i=0;i<n;i++){
            assert(!(a[i]&b[i]));
            u[i]=all^(a[i]|b[i]|(1<<i));
            int s=0;for(int j=0;j<n;j++)if(a[i]>>j&1)s|=a[j];
            assert(!(s&b[i])&&(s&u[i])==u[i]);
        }
        return true;
    }
    bool prime()const {
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            int s=(1<<i)|(1<<j),queue=1<<j;
            while(queue&&s!=all){
                int k=__builtin_ctz(queue);queue&=queue-1;
                int next=((a[k]^a[i])|(b[k]^b[i]))&~s;
                s|=next;queue|=next;
            }
            if(s!=all)return false;
        }
        return true;
    }
    void show(int active)const{
        cerr<<n<<" R="<<active;
        for(int i=0;i<n;i++)cerr<<" "<<a[i];
        cerr<<endl;
    }

    bool visit(int hi,int lo,Counts& c)const{
        c.test++;
        I H[M][M+1]={};
        int turns=all^hi;
        int free=turns^lo;
        int r[M]={},p[M]={};
        for(int i=0;i<n;i++){
            r[i]=pc(b[i]&free)-int((lo>>i)&1);
            p[i]=pc(b[i]&free);
            H[i][n]=3*(pc(free)-1+r[i]);
            for(int j=i;j<n;j++){
                int gram=pc(b[i]&b[j]&free);
                if((lo>>i)&1)gram-=1+(a[i]>>j&1);
                if((lo>>j)&1)gram-=1+(a[j]>>i&1);
                if(i==j && (lo>>i&1))gram--;
                // Rows for C are 1 + adjacency. For L the term is
                // (1 + A)^t(1 + A) - (1 + A + e)^t(1 + A + e).
                H[i][j]=3*(pc(free)-1+p[i]+pc(b[j]&free)+gram)+((u[i]>>j)&1);
            }
        }
        I prev=1;
        for(int k=0;k<n;k++){
            I v=H[k][k];if(v<=0)return false;
            for(int i=k+1;i<n;i++)
                for(int j=i;j<=n;j++){
                    I num=sub(mul(v,H[i][j]),mul(H[k][i],H[k][j]));
                    assert(num%prev==0);
                    H[i][j]=num/prev;
                }
            prev=v;
        }
        c.pd++;
        I den=prev,w[M]={},tot=0;
        for(int i=n-1;i>=0;i--){
            I rhs=mul(H[i][n],den);
            for(int j=i+1;j<n;j++)rhs=sub(rhs,mul(H[i][j],w[j]));
            assert(rhs%H[i][i]==0);
            w[i]=rhs/H[i][i];
            if(w[i]<=0)return true;
            tot=sub(tot,-w[i]);
        }
        I q=den-tot;
        if(q<=0||q>=tot)return true;
        I y[M]={},x[M]={},Y=0;
        bool interior=true;
        for(int i=0;i<n;i++){
            I d=q;
            for(int j=0;j<n;j++)if(a[i]>>j&1)d=sub(d,w[j]);
            if((d<0)!=bool(hi>>i&1) || (d>w[i])!=bool(lo>>i&1))return true;
            y[i]=max(I(0),min(d,w[i]));
            x[i]=w[i]-y[i]; // twice the x of the complementarity statement
            if(!x[i]||!y[i])interior=false;
            Y=sub(Y,-y[i]);
        }
        I gap=mul(3,q-Y);
        I val=-mul(mul(3,q),q);
        for(int i=0;i<n;i++){
            I m=0,v=0,h=q,blank=0;
            for(int j=0;j<n;j++){
                if(b[i]>>j&1)m=sub(m,-mul(3,y[j]));
                if(a[i]>>j&1){
                    v=sub(v,-mul(3,x[j]));
                    h=sub(h,w[j]);
                }
                if(u[i]>>j&1){
                    m=sub(m,w[j]);blank=sub(blank,-w[j]);
                    v=sub(v,sub(x[j],-mul(4,y[j])));
                }
            }
            // v is twice n. The lower bound uses x twice as large as in the notes.
            assert(m>=gap && v>=2*gap);
            assert(!x[i]||m==gap);
            assert(!y[i]||v==2*gap);
            val=sub(val,-mul(w[i],blank));
            auto sq=[](I a){return a>0?mul(a,a):I(0);};
            val=sub(val,-mul(3,sub(sq(h),sq(h-w[i]))));
        }
        assert(val==-mul(gap,den));
        c.feas++;c.inner+=interior;
        if(points){
            points<<n<<" "<<hi<<" "<<lo;
            for(int i=0;i<n;i++)points<<" "<<a[i];
            points<<'\n';
        }
        if(gap>0){show(free);cerr<<"negative value"<<endl;c.neg++;exit(1);}
        if(gap==0)c.bound++;
        c.low=min(c.low,-double(gap)/double(den));
        if(gap<0)c.low2=min(c.low2,-double(gap)/double(den));
        return true;
    }
    void lower(int hi,int lo,int head,Counts& c)const{
        for(int i=head;i<n;i++){
            int mask=1<<i;
            if(visit(hi|mask,lo,c))lower(hi|mask,lo,i+1,c);
            if(visit(hi,lo|mask,c))lower(hi,lo|mask,i+1,c);
        }
    }
    void scan(Counts& c)const{
        c.input++;
        if(n==1||!prime())return;
        c.prime++;
        if(!visit(0,0,c))return;
        c.full++;
        lower(0,0,0,c);
    }
};
int main(int argc,char**argv){
    assert(argc==2||argc==3);
    if(argc==3)points.open(argv[2]);
    ifstream f(argv[1]);assert(f);
    Graph g;Counts c;
    // Reject a truncated run or an unexpected order distribution.
    const int expected[]={0,1,1,1,2,4,11,43,279,2924,50335,1383082};
    int counts[12]={};
    cout<<"n input prime full_PD systems PD feasible equality min least_strict negative interior"<<endl;
    while(g.read(f)){
        assert(g.n<=11 && g.n>=c.n);
        counts[g.n]++;
        if(c.n!=g.n){c.output();c=Counts();c.n=g.n;}
        g.scan(c);
    }
    assert(f.eof() && !f.bad());c.output();
    for(int i=1;i<=11;i++)assert(counts[i]==expected[i]);
}
