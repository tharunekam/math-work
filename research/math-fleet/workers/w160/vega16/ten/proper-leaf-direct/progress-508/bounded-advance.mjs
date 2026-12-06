export function advance(root, donors, poly, tri, price, verifyLeaf, limit, epoch) {
  const points=tri.simplices[508].map(i=>poly.vertices[i].map(x=>256*x));
  const edges=poly.graphs.find(g=>g.key===poly.target).edges;
  function children(p,[i,j]) {const mid=p[i].map((x,k)=>(x+p[j][k])/2);if(!mid.every(Number.isSafeInteger))return null;const a=p.slice(),b=p.slice();a[j]=mid;b[i]=mid;return [a,b];}
  function flatten(tree){const yes=[],todo=[];function step(t,p,path){if(t.policies){yes.push({p,codes:t.policies.map(row=>row[1])});return}if(!t.children){todo.push({t,p,path});return}const v=children(p,t.edge);if(!v)throw Error("nonintegral existing midpoint");step(t.children[0],v[0],path+"0");step(t.children[1],v[1],path+"1");}step(tree,points,"");return {yes,todo};}
  const current=flatten(root),prior=flatten(donors),before=current.todo.length;
  function nearby(p,ys,n){return ys.map(a=>[a.p.reduce((s,v,i)=>s+v.reduce((t,w,j)=>t+Math.abs(w-p[i][j]),0),0),a.codes]).sort((a,b)=>a[0]-b[0]).slice(0,n).flatMap(r=>r[1]);}
  const todo=current.todo.sort((x,y)=>x.path.length-y.path.length||x.path.localeCompare(y.path)).slice(0,limit);
  let fresh=0,split=0,stuck=0;
  for(const {t,p,path} of todo) {
    const seeds=[...nearby(p,current.yes,4),...nearby(p,prior.yes,2)];
    const ans=price(p,edges,epoch%3===2?84:67,(508+4381*(epoch+1)+parseInt("1"+path,2))>>>0,seeds);
    if(ans.policies){verifyLeaf(p,ans.policies,edges);for(let k of Object.keys(t))delete t[k];t.policies=ans.policies;current.yes.push({p,codes:ans.policies.map(x=>x[1])});fresh++;continue;}
    let e=ans.edge;
    if(!children(p,e)||path.length%3===2){
      const choices=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(children(p,[i,j])){const size=p[i].reduce((a,x,k)=>a+Math.abs(x-p[j][k]),0);if(size)choices.push([size,i,j]);}
      if(!choices.length){stuck++;continue;}choices.sort((a,b)=>b[0]-a[0]);e=choices[0].slice(1);
    }
    for(let k of Object.keys(t))delete t[k];t.edge=e;t.children=[{pending:true,edge:e},{pending:true,edge:e}];split++;
  }
  const open=flatten(root),exp=open.todo.reduce((n,t)=>Math.max(n,t.path.length),0);
  return {epoch,before,queries:todo.length,fresh,split,stuck,positive:open.yes.length,pending:open.todo.length,open_volume:[open.todo.reduce((n,q)=>n+2**(exp-q.path.length),0),2**exp]};
}
