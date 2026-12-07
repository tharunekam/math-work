function pairDomains(full,rows,order,local,H,J){
 const u=Object.fromEntries(Object.entries(J).map(([n,x])=>[n,x.slice()]));for(let {n,cur} of rows)(u[n]||=[]).push(cur);let n=full.length,weights15=[];for(let [s,cs] of Object.entries(u))if(+s<=15)for(let z of cs)weights15.push(weights(15,+s,z,Math.max(...full)));const nd=order.map(a=>full.filter(x=>x===a).length),all=[];for(let k=0;k<order.length;k++)for(let i=0;i<local[k].length;i++)all.push({deg:order[k],klass:k,id:i,...local[k][i]});const key=t=>t.klass+'/'+t.id,D=new Map;
 for(let L of all)for(let R of all){if(L===R&&nd[L.klass]===1)continue;const opts=[];for(let arc=-1;arc<=1;arc++){const to=+(arc===1),from=+(arc===-1),li=L.inc.slice(),ri=R.inc.slice();li[R.klass]-=from;ri[L.klass]-=to;if(li.some(x=>x<0)||ri.some(x=>x<0))continue;
 const ns=nd.map((v,i)=>v-(L.klass===i)-(R.klass===i)),cm=[];function visit(j){if(j<nd.length){for(let v=Math.max(0,li[j]+ri[j]-ns[j]);v<=Math.min(li[j],ri[j]);v++){cm[j]=v;visit(j+1);}return;}
 const hist=Array(9).fill(0);for(let k=0;k<order.length;k++){let d=order[k],both=cm[k],one=li[k]+ri[k]-2*both,zero=ns[k]-one-both;hist[d-2]+=both;hist[d-1]+=one;hist[d]+=zero;}
 const f=hist.reduce((s,v,i)=>s+v*C(i,2),0),A15=hist.reduce((s,v,i)=>s+v*i,0),efork=cm.reduce((a,b)=>a+b)+(L.deg-1)*to+(R.deg-1)*from;if(A15!==68+L.b+R.b+to+from)throw Error('arc identity');
 let cut=Math.min(272,455-f,Math.floor((253+455-f)/2),Math.floor((523+455-f)/3),Math.floor((624-A15)/2));for(let z of weights15){let q=z.b;for(let j=0;j<z.a.length;j++)q-=z.a[j]*hist[j];cut=Math.min(cut,Math.floor(q/z.e));}
 for(let hp=0;hp<=Math.min(L.hMax,R.hMax,15-efork);hp++){let c=15-efork-hp,e=404-L.p-R.p+c,h=H-L.hMax-R.hMax+hp;if(c<0||e>cut||h<0||e+h+f!==455)continue;
function cloneOK(A,B,ab,ba,incA,incB){const deltaE=B.p+B.deg-A.p-c-ba,deltaArc=A.b-B.b-ab-ba,newE=404+deltaE,newA=100+deltaArc;
 if(newE>405||newE===405&&newA>96||newE+newA>504||4*newE+newA>1716)return false;
 const child=Array(17).fill(0);for(let s=0;s<order.length;s++){let d=order[s],less=incA[s]-cm[s],more=incB[s]-cm[s],same=ns[s]-less-more;child[d-1]+=less;child[d+1]+=more;child[d]+=same;}child[B.deg-ba]+=2;
 const forks=child.reduce((s,x,d)=>s+x*C(d,2),0),newH=680-newE-forks;if(newE-newH>377||newH<0)return false;
 if(newE===404&&newA===100){let dcopy=B.deg-ba;if(newH===30){if(child[5]!==3||child[6]!==13||child[7]!==1)return false;let pNew=B.p-c+dcopy,hNew=B.hMax-hp+B.b-(ab+ba===0);if(pNew-hNew!==66)return false;}else if(newH===31){if(child[5]!==2||child[6]!==15)return false;}else return false;}return true;}
 if(!cloneOK(L,R,to,from,li,ri)||!cloneOK(R,L,from,to,ri,li))continue; opts.push({c,hp,to,from,cm:cm.slice(),e,A:A15,h});}}visit(0);}
 D.set(key(L)+'|'+key(R),opts);}return {all,key,D};}