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
function verifyDeficits(graphCase) {
 const {k,l,limit,classes}=graphCase,n=limit-1,all=(1<<n)-1;
 const ramsey=(x,y)=>{if(x>y)return ramsey(y,x);if(x===1)return 1;if(x===2)return y;if(x===3&&y===3)return 6;if(x===3&&y===4)return 9;throw Error('unexpected threshold '+x+','+y);};
 const summary={labeled_subsets:0,local_forces_positive:0,external_forces_positive:0,at_least_one_positive:0,at_least_one_positive_tight:0,max_local_lower:0,max_external_lower:0,examples:[]};
 for(const {canonical_upper_triangle_code:code,labeled_copies:weight} of classes){
  const adj=new Int32Array(n),red=new Uint8Array(all+1),blue=new Uint8Array(all+1),count=new Uint8Array(all+1);
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((code>>(i*(i-1)/2+j))&1){adj[i]|=1<<j;adj[j]|=1<<i;}
  for(let s=0;s<=all;s++){
   if(s){const b=s&-s,v=31-Math.clz32(b),rest=s^b;count[s]=1+count[rest];red[s]=Math.max(red[rest],1+red[rest&adj[v]]);blue[s]=Math.max(blue[rest],1+blue[rest&~adj[v]]);}
   let z=0;for(let v=0;v<n;v++)if(!(s>>v&1)){const p=adj[v]&s;if(p!==0&&p!==s)z++;}
   const r=red[s],b=blue[s],internal=ramsey(r+1,b+1)-1-count[s],external=ramsey(k,l)+1-count[s]-ramsey(k-r,l)-ramsey(l-b,k);
   if(Math.max(internal,external)>z)throw Error('deficit bound violation');
   const best=Math.max(internal,external);summary.labeled_subsets+=weight;
   if(internal>0)summary.local_forces_positive+=weight;if(external>0)summary.external_forces_positive+=weight;
   if(best>0){summary.at_least_one_positive+=weight;if(best===z)summary.at_least_one_positive_tight+=weight;}
   summary.max_local_lower=Math.max(summary.max_local_lower,internal);summary.max_external_lower=Math.max(summary.max_external_lower,external);
   if(best>0&&z===best&&!summary.examples.some(e=>e.r===r&&e.b===b&&e.size===count[s])){
    summary.examples.push({code,mask:s,size:count[s],r,b,z,internal,external});
   }
  }
 }return summary;
}
const result={description:'All labeled forbidden-clique avoiders and all proper homogeneous subsets at the final two orders.',encoding:'canonical integer uses bit i*(i-1)/2+j for unordered pair 0<=j<i',cases:[census(3,3,6),census(3,4,9)]};
result.deficit_checks=result.cases.map(c=>({k:c.k,l:c.l,...verifyDeficits(c)}));
console.log(JSON.stringify(result,null,2));
