#define main original_main
#include "radius11-ac-budget.cpp"
#undef main
#include <set>
using Cells=set<pair<int,int>>;
bool ref(Cells& cells,U unused){
 if(cells.empty())return unused==0;
 if(!unused)return false;
 // Ordered (y,x) first free cell is the top-left corner in any completion.
 auto [y,x]=*cells.begin();
 for(U todo=unused;todo;todo&=todo-1){int i=low(todo),n=label(i);
  for(int r=0;r<2;r++){int w=n+r,h=n+1-r;bool ok=true;Cells part;
   for(int yy=y;yy<y+h;yy++)for(int xx=x;xx<x+w;xx++){
    if(!cells.count({yy,xx}))ok=false;else part.insert({yy,xx});
   }
   if(!ok)continue;for(auto c:part)cells.erase(c);
   bool yes=ref(cells,unused^bit(i));cells.insert(part.begin(),part.end());if(yes)return true;
  }
 }return false;
}
Board asBoard(const Cells& c){Board b{};for(auto[y,x]:c)b[y][x/64]|=bit(x%64);return b;}
int main(){init();mt19937 rng(11062026);int yes=0,no=0,caps=0;
 for(int t=0;t<1000;t++){
  Cells c;U a=0;int cnt=1+t%3;
  // Actual labels 1,4,7; use independently generated disjoint placements.
  for(int i=0;i<cnt;i++){a|=bit(i);int n=label(i),r=rng()%2,w=n+r,h=n+1-r,x=60+(i*13),y=3+rng()%15;
   for(int yy=y;yy<y+h;yy++)for(int xx=x;xx<x+w;xx++)assert(c.emplace(yy,xx).second);
  }
  // Area-preserving perturbed cases (including disconnected unit cells).
  if(t%2){auto it=c.begin();advance(it,rng()%c.size());c.erase(it);assert(c.emplace(100,100).second);}
  auto d=c;bool expected=ref(d,a);assert(d==c);auto b=asBoard(c);ans.clear();dfsLimit=~0ULL;bool actual=dfs(b,a);assert(actual==expected);(actual?yes:no)++;
  if(actual){b=asBoard(c);ans.clear();dfsLimit=nodes;try{dfs(b,a);assert(false);}catch(BudgetExceeded&){caps++;}dfsLimit=~0ULL;assert(dfs(b,a));}
 }
 cout<<"independent cellwise full-tiling controls="<<yes+no<<" positive="<<yes<<" negative="<<no<<" forced-budget-replays="<<caps<<" mismatches=0\n";
}
