import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

function makeRegularSegments(data) {
 const q=data.center_numerators,n=q.length,R=q.map((_,i)=>i),ea=data.edges
 const g=(a,b)=>b?g(b,a%b):a
 const rat=(num,den)=>{if(den<0){num=-num;den=-den}const d=g(Math.abs(num),den);return [num/d,den/d]}
 const lt=(x,y)=>x[0]*y[1]<y[0]*x[1]
 const lhs=q.map(x=>26*x),slope=q.map(x=>70-26*x)
 const out=[]
 function interval(b0,b1,iv){if(b1===0)return b0>=0;if(b1>0){const lo=rat(-b0,b1);if(lt(iv[0],lo))iv[0]=lo}else{const hi=rat(-b0,b1);if(lt(hi,iv[1]))iv[1]=hi}return !lt(iv[1],iv[0])}
 for(const p of R)for(let mask=0;mask<8192;mask++) if(!(mask>>p&1)){
   const s=R.map(i=>mask>>i&1?lhs[i]:0),d=R.map(i=>mask>>i&1?slope[i]:0)
   s[p]=455-s.reduce((a,b)=>a+b,0);d[p]=-d.reduce((a,b)=>a+b,0)
   const iv=[[0,1],[1,1]]
   if(!interval(s[p],d[p],iv)||!interval(lhs[p]-s[p],slope[p]-d[p],iv))continue
   const poly=ea.reduce(([a,b,c],[i,j])=>[a+s[i]*s[j],b+s[i]*d[j]+s[j]*d[i],c+d[i]*d[j]],[0,0,0])
   out.push({p,mask,iv,poly})
 }
 return out
}

function auditRegularSegment(data,policies){
 const targets=[{p:1,mask:3396,iv:[[0,1],[13,48]],poly:[14872,-1534,-1088]},{p:0,mask:3398,iv:[[13,48],[1,1]],poly:[13858,2314,-1472]}]
 const less=(x,y)=>BigInt(x[0])*BigInt(y[1])<BigInt(y[0])*BigInt(x[1])
 const value=(poly,[a,b])=>{const [x,y,z]=poly.map(BigInt);a=BigInt(a);b=BigInt(b);return x*b*b+y*a*b+z*a*a}
 const cmp=(l,r,msg)=>{if(l<r)throw Error(msg)}
 const counts={testable:policies.length,pieces:0,interior_vertices:0,identical_polynomials:0}
 for(const target of targets){
   const v=policies.find(x=>x.p===target.p&&x.mask===target.mask)
   if(JSON.stringify(v)!==JSON.stringify(target))throw Error('Wrong original selector')
 }
 for(const r of policies)for(const t of targets){
   const lo=less(r.iv[0],t.iv[0])?t.iv[0]:r.iv[0],hi=less(r.iv[1],t.iv[1])?r.iv[1]:t.iv[1]
   if(less(hi,lo))continue
   counts.pieces++
   const e=r.poly.map((v,i)=>v-t.poly[i])
   cmp(value(e,lo),0n,'Negative lower endpoint')
   cmp(value(e,hi),0n,'Negative upper endpoint')
   if(e[2]>0){
     const v=[-e[1],2*e[2]]
     if(less(lo,v)&&less(v,hi)){counts.interior_vertices++;cmp(4n*BigInt(e[0])*BigInt(e[2])-BigInt(e[1])**2n,0n,'Negative interior vertex')}
   }
   if(e.every(x=>x===0))counts.identical_polynomials++
 }
 const q=data.center_numerators,mid=q.map(x=>x+1),w=mid.map((v,i)=>(3398>>i&1)*v)
 const edges=data.edges,cut=edges.reduce((s,[i,j])=>s+w[i]*w[j],0)
 if(mid.reduce((a,b)=>a+b,0)!==48||w.reduce((a,b)=>a+b,0)!==24||cut!==40)throw Error('Breakpoint witness')
 const reduce=(n,d)=>{function g(a,b){return b?g(b,a%b):a}const divisor=g(n,d);return [Number(n/divisor),Number(d/divisor)]}
 const values=[ [targets[0],[0,1]], [targets[0],[13,48]], [targets[1],[1157,1472]],[targets[1],[1,1]] ].map(([t,par])=>({t:par,energy:reduce(value(t.poly,par),910n**2n*BigInt(par[1])**2n)}))
 if(values.map(a=>a.energy.join('/')).join()!=='22/1225,5/288,105/5888,3/169')throw Error('Extremal values')
 return {source:data.source_sha256,parameter:'w(t) = (1-t) q/35 + t U, 0 <= t <= 1',capacity_numerator_at_zero:q.map(x=>26*x),capacity_numerator_at_one:Array(13).fill(70),weight_denominator:910,half_numerator:455,energy_denominator:828100,candidate_pivot_masks:13*4096,feasible_policy_domains:counts.testable,distinct_cost_polynomials:new Set(policies.map(v=>v.poly.join(','))).size,interval_comparisons:counts.pieces,positive_quadratic_interior_vertex_checks:counts.interior_vertices,identical_polynomial_comparisons:counts.identical_polynomials,minimizing_policies:targets,extrema:values,breakpoint_capacities_over_48:mid,breakpoint_half_over_48:w,breakpoint_unordered_numerator:40,breakpoint_independent_mass:'17/48'}
}
const certificate=readFileSync(process.argv[2],'utf8')
if(createHash('sha256').update(certificate).digest('hex')!=='d98bd6e61fc5c526ec9396a772c84482f9c6e44721cdb897ecbd799a849ab455')throw Error('Wrong original center certificate')
const data=JSON.parse(certificate)
process.stdout.write(JSON.stringify(auditRegularSegment(data,makeRegularSegments(data)),null,2)+'\n')
