// A geometric line through a known point of a closed plane equates membership
// of its other two points. Translation invariance gives a small set of offsets.
export function lineOffsets(g, assignments) {
 const {n,add,sub,rep,opp}=g,result=new Map(),D=new Int16Array(n).fill(-1);
 for(const [a,s]of assignments)for(const d of s?[rep[a],rep[add(a,s)],rep[sub(a,s)]]:[rep[a]]){
  if(!d||D[d]>=0&&D[d]!==s)throw Error('contradictory specified Steiner lines');D[d]=s;
  for(const x of [d,opp[d]]){const y=sub(s,x);if(!y||y===x)throw Error('degenerate specified line');const u=Math.min(x,y),v=Math.max(x,y);result.set(n*u+v,[u,v]);}
 }
 return [...result.values()];
}

export function permanentLineClosure(g,K,physical,known) {
 const {n,add}=g,V=physical.length,F=V/n,parent=new Uint32Array(K),head=new Int32Array(V).fill(-1),tail=new Int32Array(V).fill(-1),next=new Int32Array(V).fill(-1),status=new Uint8Array(V),P=[],counts=new Uint8Array(F),offsets=lineOffsets(g,known);
 const root=x=>{let y=x;while(parent[y]!==y)y=parent[y];while(parent[x]!==x){const a=parent[x];parent[x]=y;x=a;}return y;};
 for(let i=0;i<V;i++){const r=root(i);next[i]=head[r];head[r]=i;if(tail[r]<0)tail[r]=i;const s=physical[i];if(s&&status[r]&&status[r]!==s)return {conflict:{kind:'conflicting old base classes',i,r}};if(s)status[r]=s;}
 for(let i=0;i<V;i++)if(status[parent[i]]===1){P.push(i);if(++counts[i/n|0]>27)return {conflict:{kind:'28 members from initial equivalence classes',fragment:i/n|0}};}
 function merge(x,y,p){
  let a=root(x),b=root(y);if(a===b)return null;const s=status[a],t=status[b];if(s&&t&&s!==t)return {kind:'opposite forced membership labels',pivot:p,pair:[x,y],status:[s,t]};
  if((s===1&&!t)||(t===1&&!s))for(let w=head[t===1?a:b];w>=0;w=next[w]){P.push(w);if(++counts[w/n|0]>27)return {kind:'28 positive plane members in line closure',fragment:w/n|0,link:[p,x,y]};}
  if(a>b)[a,b]=[b,a];parent[b]=a;status[a]=s||t;next[tail[a]]=head[b];tail[a]=tail[b];return null;
 }
 let advances=0;for(let j=0;j<P.length;j++){const v=P[j],f=v/n|0,p=v%n;for(const[a,b]of offsets){const x=f*n+add(p,a),y=f*n+add(p,b);if(root(x)!==root(y))advances++;const e=merge(x,y,v);if(e)return {conflict:e};}}
 for(let i=0;i<V;i++)parent[i]=root(i);
 return {parent,head,next,status,counts,positives:P,knownOffsets:offsets,advances};
}

export function oneLineClosure(g,base,d,t) {
 const {n,add}=g,added=lineOffsets(g,[[d,t]]),offsets=[...base.knownOffsets,...added],P=base.positives,extra=[],counts=new Uint8Array(base.counts),table=new Map(),states=[];
 const stateOf=r=>{let z=table.get(r);if(z===undefined){z=states.length;table.set(r,z);states.push({p:z,classes:[r],s:base.status[r]});}return z;};
 const root=z=>{while(states[z].p!==z){states[z].p=states[states[z].p].p;z=states[z].p;}return z;};
 function merge(q1,q2,p){const r=base.parent[q1],s=base.parent[q2];if(r===s)return null;let a=root(stateOf(r)),b=root(stateOf(s));if(a===b)return null;
  const x=states[a].s,y=states[b].s;if(x&&y&&x!==y)return {kind:'opposite conditional memberships',positive_pivot:p,pair:[q1,q2],side_labels:[x,y],base_classes:[r,s]};
  if((x===1&&!y)||(y===1&&!x)){for(const c of states[y===1?a:b].classes)for(let w=base.head[c];w>=0;w=base.next[w]){
      extra.push(w);if(++counts[w/n|0]>27)return {kind:'conditional line forces 28 positive members',fragment:w/n|0,last_point:w%n,positive_pivot:p,pair:[q1,q2]};
  }}
  if(states[a].classes.length<states[b].classes.length)[a,b]=[b,a];states[b].p=a;states[a].s=x||y;
  for(const c of states[b].classes)states[a].classes.push(c);states[b].classes=[];return null;
 }
 function visit(v,pairs){const f=v/n|0,p=v%n;for(const [a,b]of pairs){const e=merge(n*f+add(p,a),n*f+add(p,b),v);if(e)return e;}return null;}
 for(const x of P){const e=visit(x,added);if(e)return {conflict:e,forced_new_points:extra.length};}
 for(let j=0;j<extra.length;j++){const e=visit(extra[j],offsets);if(e)return {conflict:e,forced_new_points:extra.length};}
 return {conflict:null,forced_new_points:extra.length,additional_positive_indices:extra};
}
