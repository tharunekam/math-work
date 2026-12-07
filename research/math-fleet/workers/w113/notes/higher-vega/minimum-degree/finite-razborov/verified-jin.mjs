function jinData(){
 const need=(p,why)=>{if(!p)throw Error(why)},R=[594,165,330,660,297,1042,1029,1034,1044,1033,992],wt=[3,3,3,3,3,2,2,2,2,2,4],n=11,idx=[...Array(n).keys()], bit=(m,i)=>(m>>i)&1;
 const E=idx.flatMap(i=>idx.filter(j=>i<j&&bit(R[i],j)).map(j=>[i,j]));
 const ind=m=>E.every(([i,j])=>!bit(m,i)||!bit(m,j)),weight=m=>idx.reduce((a,i)=>a+bit(m,i)*wt[i],0),score={},tight=[];
 for(let m=0;m<(1<<n);m++)if(ind(m)){let s=weight(m);score[s]=(score[s]||0)+1;if(s===10)tight.push(m)}
 need(!Object.keys(score).some(v=>v>10)&&JSON.stringify(tight)===JSON.stringify([...R].sort((a,b)=>a-b)),'rows');
 const diag=idx.map(i=>idx.map(j=>bit(R[i],j)));
 for(let i of idx)for(let j of idx){need(diag[i][j]===diag[j][i],'symmetry');need((R[i]&R[j])===0?!!diag[i][j]:!diag[i][j],'physical disjointness');}
 function det(A){if(!A.length)return 1;let M=A.map(l=>[...l]),sign=1,den=1;for(let k=0;k<M.length-1;k++){let p=k;while(p<M.length&&!M[p][k])p++;if(p===M.length)return 0;if(p!==k){[M[k],M[p]]=[M[p],M[k]];sign=-sign}
  for(let i=k+1;i<M.length;i++)for(let j=k+1;j<M.length;j++){const v=M[k][k]*M[i][j]-M[i][k]*M[k][j];need(v%den===0,'exact determinant');M[i][j]=v/den;}den=M[k][k];}return sign*M[M.length-1][M.length-1];}
 const D=det(diag);need(D===-10,'det');let inv10=idx.map(i=>idx.map(j=>10*(-1)**(i+j)*det(diag.filter((_,r)=>r!==j).map(row=>row.filter((_,k)=>k!==i)))/D));
 for(let i of idx){need(inv10[i].reduce((a,b)=>a+b,0)===wt[i],'row sum');for(let j of idx)need(inv10[i].reduce((a,b,k)=>a+b*diag[k][j],0)===(i===j?10:0),'matrix');}
 const fill=489,pivot=9,fullEdges=E.filter(([i,j])=>bit(fill,i)&&bit(fill,j)),pcost=idx.filter(i=>bit(fill,i)&&diag[i][pivot]).reduce((a,b)=>a+wt[b],0);
 need(weight(fill)===14&&!bit(fill,pivot)&&pcost===6&&fullEdges.reduce((a,[i,j])=>a+wt[i]*wt[j],0)===12,'witness');
 const occ2=[],exhaust={};for(const target2 of [28,29]){let best=Infinity,arg=[],feasible=0;for(let pivot of idx)for(let m=0;m<2048;m++){if(bit(m,pivot))continue;const q=target2-2*weight(m);if(q<0||q>2*wt[pivot])continue;const z=idx.map(i=>i===pivot?q:2*wt[i]*bit(m,i)), e=E.reduce((a,[i,j])=>a+z[i]*z[j],0);feasible++;if(e<best){best=e;arg=[]}if(e===best)arg.push([m,pivot,q])};exhaust[target2]={feasible,best,attainers:arg};}
 need(exhaust[29].best===60&&exhaust[28].best===48,'physical minima');
 return {template:'Grötzsch core at the closed Jin bound',n:11,R,wt,edges:E,independent_weight_histogram:score,tight_masks:tight,determinant:D,ten_times_inverse:inv10,full_mask:fill,pivot,full_edges:fullEdges,full_mass_units:14,full_edge_units:12,pivot_neighbor_weight:pcost,quota_units:29,undirected_half_bound:{numerator:15,denominator:841},two_unit_endpoint_enumeration:exhaust};
}
function robust(J){const ids=[...Array(11).keys()],F=[0,3,5,6,7,8,9],bad=[],hist={};let actual=[0,1],witness=null,tests=0;
for(let r=0;r<2048;r++){if(!J.edges.every(([i,j])=>!((r>>i&1)&&(r>>j&1))))continue;let d=10-ids.reduce((a,j)=>a+((r>>j)&1)*J.wt[j],0);if(d>0)bad.push([r,d])}
function check(v,w,x){tests++;if(v>650*w)throw Error('failed '+JSON.stringify(x));if(v*actual[1]>actual[0]*w){actual=[v,w];witness=x}}
for(let u=0;u<128;u++){let U=F.filter((_,i)=>(u>>i)&1),a=ids.map(j=>U.reduce((s,i)=>s+J.ten_times_inverse[i][j],0)),W=U.reduce((s,i)=>s+J.wt[i],0);check(W,1,{u,U,kind:'zero'});for(let j of ids)check(W*J.wt[j]-29*a[j],J.wt[j],{u,U,kind:'anchor',j});for(let [r,d] of bad)check(W*d+29*ids.reduce((s,j)=>s+((r>>j)&1)*a[j],0),d,{u,U,kind:'nontight',r,d})}
if(actual[0]!==650*actual[1])throw Error('sharp multiplier');return {families:128,non_tight_independent_rows:bad.length,integer_inequalities:tests,largest_coefficient_ratio:actual,witness,counts_shortfall_bound:'65 e/29',degree_defect_units:'e = 10 n - 29 delta',edge_increment_normalized:'(65/2) eta',eta:'7/105125',sufficient_degree_ratio:'36243/105125'};}
const data=jinData();
console.log(JSON.stringify({data,robust:robust(data)},null,2));
