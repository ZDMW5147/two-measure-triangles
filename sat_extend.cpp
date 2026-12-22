#ifdef NDEBUG
#error This checker requires enabled assertions.
#endif
// Generate saturated oriented graphs of girth at least four by completion.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <fstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
const int M=12;
using Bit=uint16_t;
struct Graph{
    Bit row[M]={},col[M]={};
    int tag(int i)const{return M*__builtin_popcount(row[i])+__builtin_popcount(col[i]);}
    bool saturated(int n)const{
        int all=(1<<n)-1;
        for(int i=0;i<n;i++){
            int f=row[i]|col[i]|(1<<i);
            for(int s=row[i];s&&f!=all;s&=s-1)f|=row[__builtin_ctz(s)];
            if(f!=all)return false;
        }
        return true;
    }
    bool check(int n)const{
        for(int i=0;i<n;i++){
            if(((row[i]|col[i])>>i&1)||(row[i]&col[i]))return false;
            for(int j=0;j<n;j++){
                if((row[i]>>j&1)!=(col[j]>>i&1))return false;
                if((row[i]>>j&1)&&(row[j]&col[i]))return false;
            }
        }
        return true;
    }
    // Sort by degree then the multiset of neighboring degrees, and finally
    // take the minimum adjacency table over permutations preserving the keys.
    string canonical(int n)const{
        assert(n>0 && n<=M);
        int id[M]={};
        int l[M],h[M],w=0;
        array<int,2*M+1> colors[M]{};
        for(int i=0;i<n;i++){
            id[i]=i;
            colors[i][0]=tag(i);
            for(int j=0;j<n;j++){
                if(row[i]>>j&1)colors[i][1+j]=tag(j)+1;
                if(col[i]>>j&1)colors[i][1+M+j]=tag(j)+1;
            }
            sort(colors[i].begin()+1,colors[i].begin()+1+M);
            sort(colors[i].begin()+1+M,colors[i].end());
        }
        // Stable insertion sort starts each tied class in label order.
        for (int i=1;i<n;i++) {
            int a=id[i], j=i;
            while(j>0 && colors[a]<colors[id[j-1]]) {
                id[j]=id[j-1]; --j;
            }
            id[j]=a;
        }
        for(int i=0;i<n;){
            int j=i+1;while(j<n&&colors[id[i]]==colors[id[j]])j++;
            l[w]=i;h[w++]=j;
            assert(is_sorted(id+i,id+j));i=j;
        }
        string best(2*n,'\xff'),tmp(2*n,'\0');
        for(;;){
            for(int i=0;i<n;i++){
                int z=0;
                for(int j=0;j<n;j++)z|=((row[id[i]]>>id[j])&1)<<j;
                tmp[2*i]=char(z&255);tmp[2*i+1]=char(z>>8);
            }
            if(tmp<best)best=tmp;
            int p=w-1;while(p>=0&&!next_permutation(id+l[p],id+h[p]))--p;
            if(p<0)break;
        }
        return best;
    }
    Graph close(int n,int O,int B)const{
        Graph g=*this;
        g.row[n]=O;g.col[n]=B;
        for(int s=O;s;s&=s-1){
            int i=__builtin_ctz(s);
            g.row[i]&=~B;g.col[i]|=1<<n;
        }
        for(int s=B;s;s&=s-1){
            int i=__builtin_ctz(s);
            g.col[i]&=~O;g.row[i]|=1<<n;
        }
        return g;
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int lim=stoi(argv[1]);assert(lim>=1 && lim<=M);
    vector<Graph> old(1);
    ofstream os(argv[2]);assert(os);
    for(int n=0;n<lim;n++){
        vector<Graph> fresh;
        unordered_set<string> keys;
        int all=(1<<n)-1;
        for(const auto& a:old){
            int mo=0;
            for(int i=0;i<n;i++)mo=max(mo,__builtin_popcount(a.row[i]));
            for(int O=0;O<=all;O++){
                for(int B=all^O;;B=(B-1)&(all^O)){
                    if(__builtin_popcount(O|B)<mo){if(!B)break;continue;}
                    Graph b=a.close(n,O,B);
                    int level=b.tag(n);
                    bool ok=true;for(int i=0;i<n;i++)if(level<b.tag(i)){ok=false;break;}
                    if(ok&&b.saturated(n+1)){
                        assert(b.check(n+1));
                        auto key=b.canonical(n+1);
                        if(keys.insert(key).second){
                            fresh.push_back(b);
                            os<<(n+1);for(int i=0;i<=n;i++)os<<' '<<b.row[i];os<<'\n';
                        }
                    }
                    if(!B)break;
                }
            }
        }
        cerr<<n+1<<' '<<fresh.size()<<endl;
        old.swap(fresh);os.flush();assert(os);
    }
}
