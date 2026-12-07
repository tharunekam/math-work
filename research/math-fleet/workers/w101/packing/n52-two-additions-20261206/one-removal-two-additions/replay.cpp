#define main base_main
#include "base.cpp"
#undef main
int main(int argc,char**argv){assert(argc==3);for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}ifstream s("seed.txt"),f(argv[1]);T t;set<int> used;B b=square(S);while(f>>t.n>>t.x>>t.y>>t.w>>t.h){assert(used.insert(t.n).second&&fits(b,t));assert((t.w==t.n&&t.h==t.n+1)||(t.h==t.n&&t.w==t.n+1));flip(b,t);frame.push_back(t);}while(s>>t.n>>t.x>>t.y>>t.w>>t.h)if(!used.count(t.n))labels.push_back(t.n);assert(used.size()==15&&labels.size()==17);cap=stoi(argv[2]);rem=bit(labels.size())-1;check(b);cout<<"FINAL tried="<<tried<<" linebad="<<badline<<" pass="<<good<<" failed="<<failed<<" unknown="<<unknown<<" nodes="<<visits<<" solved="<<solved<<"\n";}
