#define main base_main
#include "disjoint-base.cpp"
#undef main
// Independent label-to-bin brute force, no subset-sum pruning or sorting.
bool brute(const vector<int>& lens,U rem,int i,vector<int>& sum){
 if(i==(int)labels.size())return lens==sum;
 if(brute(lens,rem,i+1,sum))return true;
 if(rem&bit(i))for(size_t j=0;j<lens.size();j++)for(int d:{labels[i],labels[i]+1})if(sum[j]+d<=lens[j]){sum[j]+=d;bool ok=brute(lens,rem,i+1,sum);sum[j]-=d;if(ok)return true;}
 return false;
}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612082042ULL);int pass=0,strict=0;
 for(int i=0;i<5000;i++){labels.clear();for(int j=0;j<1+i%8;j++)labels.push_back(1+g()%14);U rem=g()&(bit(labels.size())-1);vector<int> lens;for(int j=0;j<1+i%4;j++)lens.push_back(1+g()%30);vector<int> sum(lens.size());bool a=brute(lens,rem,0,sum),b=disjointRuns(lens,rem);assert(a==b);pass+=a;bitset<S+1> u;u[0]=1;for(int v:lens)u|=u<<v;bool old=(u&~cachedReach(rem)).none();assert(!b||old);strict+=old&&!b;}
 labels={2,4};assert(cachedReach(3)[2]&&cachedReach(3)[4]&&!disjointRuns({2,2},3));
 for(int i=0;i<500;i++){labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%15);U rem=g()&255;B b{};for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;flip(b,{n,20*j,20,w,h});}assert(disjointLine(b,rem));}
 cout<<"comparisons=5000 feasible="<<pass<<" strictly_stronger="<<strict<<" positive_boards=500 explicit_strict=1\n";
}
