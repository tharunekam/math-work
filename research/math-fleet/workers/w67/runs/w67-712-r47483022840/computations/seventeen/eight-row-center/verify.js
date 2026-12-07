function markedRows(key){
 const [b,lowDest,lowIncoming,p,h]=key,g=[1,8,8],X=[],Z=[],vars=[],L=448;
 function C(n,k){if(k<0||k>n)return 0;let x=1;for(let j=1;j<=k;j++)x=x*(n-j+1)/j;return x;}
 function choices(s,t){return t.reduce((a,k,i)=>a*C(s[i],k),1);}
 for(let c=0;c<=1;c++)for(let d=0;d<=3-c;d++){let t=[c,d,3-c-d],m=choices(g,t);if(m){X.push({t,m,i:vars.length});vars.push(m);}}
 for(let src=0;src<3;src++)for(let degree of [5,6,8])for(let c=0;c<2;c++)for(let d=0;d<=degree-c;d++){
  const o=[c,d,degree-c-d];if(o.some((v,j)=>v>g[j]-Number(j===src)))continue;
  if(src===0&&(degree!==8||c||d!==8))continue;if(src===1&&c)continue;
  Z.push({i:vars.length,src,degree,o});vars.push(8);
 }
 const zero=()=>Array(vars.length).fill(0),row=rule=>{let a=zero();for(const x of Z)a[x.i]=rule(x);return a;},rows={};
 function LE(name,a,bd){(rows[name]??=[]).push({a,b:bd});}
 function EQ(name,a,bd){LE(name,a,bd);LE(name,a.map(x=>-x),-bd);}
 const F=X.map(({t})=>row(x=>{const u=t.slice();u[x.src]--;return choices(x.o,u);}));
 for(let j=0;j<X.length;j++){let x=X[j],a=F[j].map(v=>L*v);a[x.i]+=L;LE('nonnegative holes '+x.t,a,L*x.m);}
 EQ('group0',row(x=>L*Number(x.src===0)),L);EQ('degree6',row(x=>L*Number(x.degree===6)),12*L);
 EQ('full arcs',row(x=>L*x.degree),100*L);EQ('ic',row(x=>L*x.o[0]),L*(8-b));EQ('lowI',row(x=>L*(x.src===2&&x.degree===5?x.o[0]:0)),L*lowIncoming);
 EQ('lowD',row(x=>L*Number(x.src===1&&x.degree===5)),L*lowDest);
 let fullE=zero(),fullH=zero(),pc=zero();
 for(let j=0;j<X.length;j++){let x=X[j];fullE[x.i]=L;fullH[x.i]=-L;pc[x.i]=L*x.t[0];for(const z of Z)fullH[z.i]-=L*F[j][z.i];}
 EQ('full E',fullE,404*L);EQ('full H',fullH,L*(28-680));EQ('pc',pc,L*p);
 for(let v=0;v<2;v++){let a=zero();for(const [j,x] of X.entries()){const k=x.t[v];a[x.i]-=3*L*k;for(const z of Z)a[z.i]-=L*k*F[j][z.i];}
 LE('G degree'+v,a,-L*(120+137)*g[v]);}
 for(const [kind,s,cap] of [['G',[1,7,7],523],['G',[0,8,7],523],['E',[1,8,0],36],['E',[1,8,6],269]]){
  const a=zero(),n=s.reduce((x,y)=>x+y,0);for(const [j,x] of X.entries()){let q=L*choices(s,x.t)/x.m;if(!Number.isInteger(q))throw Error('orbit denominator');a[x.i]=(kind==='G'?3:1)*q;if(kind==='G')for(const z of Z)a[z.i]+=q*F[j][z.i];}
  LE(kind+s.join(','),a,L*(cap+(kind==='G'?C(n,3):0)));}
 const w=zero();for(const x of X)w[x.i]=L*(1+x.t[0])*(8-x.t[1])/8;for(const z of Z)if(z.src===0)w[z.i]+=L*z.o[1]*7/8;
 LE('W-E2/01111111/11111111',w,L*404);return {rows,vars};
}
function profiles(){let out=[];for(let b=2;b<=8;b++)for(let od=0;od<=4;od++)for(let ii=0;ii<=4-od;ii++)for(let p=70;p<=72;p++){
 let a=8-b;if(a<ii||a-ii>8-(4-od))continue;let h=92-p-5*a+ii;if(h<0||h>p-65||h>2*p-137)continue;out.push([b,od,ii,p,h]);}return out;}
function verify(data){
 const all=profiles(),live=new Set(all.map(p=>p.join(',')));if(all.length!==55)throw Error('initial profiles');
 const validated=[];
 for(const z of data){let id=z.profile.join(',');if(!live.delete(id))throw Error('unknown or duplicate');
 let m=markedRows(z.profile),a=m.vars.map(()=>0n),rhs=0n;for(const [label,side,weight] of z.certificate){
 if(!Number.isInteger(weight)||weight<0)throw Error('multiplier');let r=m.rows[label][side];rhs+=BigInt(weight)*BigInt(r.b);for(let i=0;i<a.length;i++)a[i]+=BigInt(weight)*BigInt(r.a[i]);}
 let lower=a.reduce((x,v,i)=>x+(v<0n?v*BigInt(m.vars[i]):0n),0n);if(lower<=rhs||String(lower-rhs)!==z.gap)throw Error('exact gap');validated.push([id,String(lower-rhs)]);}
 return {initial:all.length,excluded:validated.length,remaining:all.filter(z=>live.has(z.join(','))),smallestGap:Math.min(...validated.map(v=>Number(v[1])))};
}
if(require.main===module)console.log(JSON.stringify(verify(require('./duals.json')),null,2));