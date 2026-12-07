export function orient(p,points){
 const dirs=[[1,0],[-1,0],[0,1],[0,-1]],mods=a=>p?(a%p+p)%p:a,by=new Map(points.map((v,i)=>[v.join(','),i]));
 const edges=points.map(([a,b])=>dirs.map(([x,y])=>by.get([mods(a+x),mods(b+y)].join(','))));
 const alive=new Set(points.map((_,j)=>j)),out=points.map(_=>4);
 for(;;){let found=false;for(const j of alive){const n=edges[j].filter(i=>alive.has(i));if(n.length<=1){if(n.length)out[j]=edges[j].indexOf(n[0]);alive.delete(j);found=true;}}if(!found)break;}
 if(alive.size){const start=[...alive][0];let j=start,prev=-1;for(let step=0;step<alive.size;step++){
   const nxt=edges[j].find(k=>alive.has(k)&&k!==prev);if(nxt===undefined)throw Error("pseudoforest orientation failed");out[j]=edges[j].indexOf(nxt);prev=j;j=nxt;
  }if(j!==start)throw Error("missing cycle closure");}
 for(let i=0;i<edges.length;i++)for(let j of edges[i])if(j!=null&&edges[i][out[i]]!==j&&edges[j][out[j]]!==i)throw Error("unoriented edge");
 return out;
}
export function lean(p,rows){
 const pair=x=>"("+x.join(',')+")",type=u=>u?"(some "+pair(u)+")":"none";
 let head="import GaussianGrid\n\nnamespace Erdos132.GaussianGrid.Order"+p+"\nopen Erdos132.GaussianGrid\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\n";
 for(const [i,r] of rows.entries()){
  const out=orient(p,r.points),C="["+r.points.map((v,i)=>"⟨"+pair(v)+","+out[i]+"⟩").join(",")+"]";
  head+="def block"+i+" : List Site := "+C+"\n";
  head+="theorem passed"+i+" : check "+p+" "+type(r.U)+" block"+i+"=true := by decide +kernel\n";
 }
 head+="\nend Erdos132.GaussianGrid.Order"+p+"\n";
 for(const i of rows.keys())head+="#print axioms Erdos132.GaussianGrid.Order"+p+".passed"+i+"\n";return head;
}