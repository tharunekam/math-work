#define main base_main
#include "stripe-base.cpp"
#undef main
void oracle(set<pair<int,int>>& out,int x,int y,U rem){if(!rem){out.emplace(x,y);return;}int e=2*((labels[low(rem)]+1)/2);U rest=rem&(rem-1);oracle(out,x+e,y,rest);oracle(out,x-e,y,rest);oracle(out,x,y+e,rest);oracle(out,x,y-e,rest);}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612082338ULL);long long tests=0;int positive=0;
 for(int i=0;i<1000;i++){labels.clear();for(int j=0;j<7;j++)labels.push_back(1+g()%12);U rem=g()&127;set<pair<int,int>> points;oracle(points,0,0,rem);for(int x=-40;x<=40;x+=2)for(int y=-40;y<=40;y+=2){assert(stripeReachable(x,y,rem)==bool(points.count({x,y})));tests++;}}
 for(int i=0;i<1000;i++){B b{};labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%15);U rem=g()&255;for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;flip(b,{n,22*j+int(g()%5),int(g()%(S-h+1)),w,h});}assert(stripeLine(b,rem));positive++;}
 for(int i=0;i<1000;i++){B b{};int x=0,y=0,c=0;for(int j=0;j<500;j++){int a=g()%S,d=g()%S;if(cell(b,a,d))continue;b[d][a/64]|=bit(a%64);x+=a%2?-1:1;y+=d%2?-1:1;c+=(a+d)%2?-1:1;}assert((stripeSums(b)==array<int,3>{x,y,c}));}
 cout<<"oracle_inventories=1000 exact_points="<<tests<<" positive_boards="<<positive<<" occupancy_comparisons=1000\n";
}
