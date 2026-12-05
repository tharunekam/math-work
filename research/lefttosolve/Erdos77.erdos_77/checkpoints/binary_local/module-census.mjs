function isomorphismClasses(graphs,n) {
 const bit=(a,b)=>1<<((Math.max(a,b)*(Math.max(a,b)-1))/2+Math.min(a,b));
 const key=row=>{let word=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((row[i]>>j)&1)word|=bit(i,j);return word;};
 const keys=new Set(graphs.map(key));const groups=[];let total=0;
 while(keys.size){const rep=keys.values().next().value;const labels=new Int8Array(n);const used=new Uint8Array(n);const orbit=new Set();
  function visit(i){if(i===n){let code=0;for(let a=0;a<n;a++)for(let b=0;b<a;b++)if(rep&bit(a,b))code|=bit(labels[a],labels[b]);orbit.add(code);return;}
   for(let v=0;v<n;v++)if(!used[v]){labels[i]=v;used[v]=1;visit(i+1);used[v]=0;}
  }
  visit(0);
  for(const h of orbit)if(!keys.delete(h))throw Error('isomorphic labeling missing from census');
  total+=orbit.size;groups.push({canonical_upper_triangle_code:Math.min(...orbit),labeled_copies:orbit.size});
 }if(total!==graphs.length)throw Error('duplicate graph in enumeration');return groups.sort((a,b)=>a.canonical_upper_triangle_code-b.canonical_upper_triangle_code);
}
function census(k,l,limit){
 const criticalRows=[];
 const adj=new Int32Array(limit), layers=Array.from({length:limit+1},()=>({graphs:0,graphsWithProperModule:0,properModules:{},mixed:0,first:null}));  
 const count=mask=>{let c=0;while(mask){mask&=mask-1;c++}return c};
 const ext=(n,red,blue)=>{let out=layers[n];out.graphs++;if(n===limit-1)criticalRows.push([...adj.slice(0,n)]);if(n===limit-1||n===limit){let any=false;let all=(1<<n)-1;
  for(let m=1;m<all;m++){const size=count(m);if(size<2)continue;let yes=true;for(let i=0;i<n&&yes;i++)if(!(m>>i&1)){let a=adj[i]&m;if(a&&a!==m)yes=false}
   if(!yes)continue;any=true;let edges=0;for(let i=0;i<n;i++)if(m>>i&1)edges+=count(adj[i]&m);let color=edges===0?'blue':edges===size*(size-1)?'red':'mixed';let key=size+'-'+color;out.properModules[key]=(out.properModules[key]||0)+1;if(color==='mixed')out.mixed++;
   if(!out.first)out.first={mask:m,colors:color,adjacencyRows:[...adj.slice(0,n)]};
  }if(any)out.graphsWithProperModule++;
 }
 if(n===limit)return;let full=(1<<n)-1;
 for(let p=0;p<=full;p++){const q=full^p;if(red.some(m=>(m&p)===m)||blue.some(m=>(m&q)===m))continue;const nr=red.slice(),nb=blue.slice();
  for(let m=p;;m=(m-1)&p){if(count(m)===k-2){let ok=true;for(let i=0;i<n&&ok;i++)if(m>>i&1&&((m^(1<<i))&~adj[i]))ok=false;if(ok)nr.push((1<<n)|m)}if(m===0)break}
  for(let m=q;;m=(m-1)&q){if(count(m)===l-2){let ok=true;for(let i=0;i<n&&ok;i++)if(m>>i&1&&(m&adj[i]))ok=false;if(ok)nb.push((1<<n)|m)}if(m===0)break}
  adj[n]=p;for(let i=0;i<n;i++)if(p>>i&1)adj[i]|=1<<n;ext(n+1,nr,nb);for(let i=0;i<n;i++)adj[i]&=full;adj[n]=0;
 }
 };ext(0,[],[]);return {k,l,limit,layers,classes:isomorphismClasses(criticalRows,limit-1)};
}
const result={description:'All labeled forbidden-clique avoiders and all proper homogeneous subsets at the final two orders.',encoding:'canonical integer uses bit i*(i-1)/2+j for unordered pair 0<=j<i',cases:[census(3,3,6),census(3,4,9)]};
console.log(JSON.stringify(result,null,2));
