'use strict';
const {Z,q,add,neg,mul,con,integer,plus,minus,sc,times,prime,gcd,quotient,key}=require('./pentagon-polynomial-field.cjs');
function setup(){const phi=q(0,1),T=[q(2),q(-1,1),q(0,-1)],one=[q(1)],s=[Z,q(1)],s2=times(s,s),old=[[q(3,-1)],[q(2,1)],sc(s2,q(3,-1)),sc(s2,q(2,1)),...T.map(t=>plus(plus(one,s2),sc(s,t)))];return {phi,T,one,s,s2,old};}
const pack=p=>p.map(v=>v.map(String)),unpack=p=>p.map(v=>v.map(BigInt));
function fracKey(n,h){if(!h.length)throw Error('zero denominator');const t=con(h.at(-1)),A=sc(n,t),B=sc(h,t),common=[...A,...B].flat().reduce(integer,0n),g=B.at(-1)[0]<0n?-common:common;return JSON.stringify([A,B].map(p=>pack(p.map(e=>e.map(x=>x/g)))));}
function run(){const {T,one,s,s2,old}=setup(),out={generic:{},finite:{},charts:0,candidates:0};const avoid=[s,minus(s,one),plus(s,one)];for(let i=0;i<7;i++)for(let j=0;j<i;j++)avoid.push(minus(old[i],old[j]));
 const keep=(v,h)=>{let f=v;while(f.length>1&&h.length){const g=gcd(f,h);if(g.length<=1)break;f=quotient(f,g);}return f;};
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){const H=plus([T[i]],sc(s,T[j])),H2=times(H,H);
  const inputs=[];for(let p=0;p<7;p++)for(let r=0;r<7;r++)inputs.push([i,p,plus(minus(minus(old[r],old[p]),s2),one)]);for(let a=0;a<3;a++)for(let p=0;p<7;p++)inputs.push([a,p,minus(one,s2)]);
  for(const [a,p,N]of inputs){out.charts++;if(!N.length)continue;const extra=[H,N,minus(N,H),plus(N,times(s,H))];if(extra.some(v=>!v.length))continue;const A=times(N,N),B=times(N,H),O=old.map(v=>times(v,H2)),D=[...T.map(t=>minus(plus(A,H2),sc(B,t))),...T.map(t=>plus(plus(A,times(s2,H2)),sc(times(s,B),t)))],diff=D.map(v=>O.map(u=>minus(v,u)));
   const clean=r=>{let f=prime(r);for(const h of [...avoid,...extra]){if(f.length<=1)break;f=keep(f,h);}return f;};const F=clean(diff[a][p]);if(F.length===1)continue;
   for(let k=0;k<6;k++)for(let l=k;l<6;l++){let f=F;for(let e=0;e<6;e++){const factors=[...diff[e],minus(D[e],D[k]),minus(D[e],D[l])];if(factors.some(v=>!v.length))continue;if(f.length){const gs=factors.map(h=>gcd(f,h)).filter(g=>g.length>1);if(!gs.length){f=one;break;}f=gcd(f,gs.reduce(times,one));}else{f=clean(factors.reduce(times,one));if(f.length===1)break;}}
    if(f.length===1)continue;out.candidates++;const fk=fracKey(N,H),tag=JSON.stringify([fk,k,l]);if(!f.length)out.generic[tag]=[pack(N),pack(H),k,l];else{const c=key(f);(out.finite[c]||={})[tag]=[pack(N),pack(H),k,l];}}
  }
 }return out;}
module.exports={setup,pack,unpack,fracKey,run};if(require.main===module)console.log(JSON.stringify(run()));