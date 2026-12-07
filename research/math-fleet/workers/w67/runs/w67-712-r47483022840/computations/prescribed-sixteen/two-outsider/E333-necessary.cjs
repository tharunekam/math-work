"use strict";
const centres={"173":{"3":{"42":1},"4":{"37":37,"38":1158,"39":11540,"40":33431,"41":26778,"42":5359,"43":138},"5":{"37":806,"38":9208,"39":32091,"40":39910,"41":15339,"42":352},"6":{"37":60,"38":167,"39":126}},"174":{"4":{"39":66,"40":309,"41":327,"42":89},"5":{"38":62,"39":275,"40":430,"41":236}}};
function turan(s,k){if(!s)return 0;if(!k)return 1000;let a=Math.floor(s/k);return k*a*(a-1)/2+(s%k)*a}
function linkCapacity(f, C, bu, bv, alphaU, alphaV, h) {
 if(C!==2)return 132;
 const pairs=t=>t*(t-1)/2;
 let best=-1;
 for(let zu=0;zu<=12;zu++)for(let zv=0;zv<=12;zv++){
  const du=bu-12+zu,dv=bv-12+zv;
  if(Math.min(du,dv)<0||du+zu>12||dv+zv>12||turan(du,alphaU)>h||turan(dv,alphaV)>h)continue;
  const good=Math.max(0,f-zu-zv), common=Math.max(0,du+dv+good-12);
  const a=Math.min(f,du,zv),b=Math.min(f,dv,zu);
  const uncovered=Math.max(0,pairs(f)-pairs(a)-pairs(b));
  const upper=132-pairs(du)-pairs(dv)-uncovered-good*common+2*h;
  best=Math.max(best,upper);
 }
 return best;
}

function compatibleF(f,su,sv,C,beta){
 const choose=x=>x*(x-1)/2,loU=Math.max(0,su+f-12),loV=Math.max(0,sv+f-12);
 for(let a=loU;a<=Math.min(su,f);a++)for(let b=loV;b<=Math.min(sv,f);b++){
  
  const common=Math.max(0,a+b-f);if(C>=1&&common)continue;
  if(choose(f)-choose(a)-choose(b)+choose(common)<=beta)return true;
 }return false;
}

function subflags(q,target=333){let slack=q+3790-12*target,nt=0,df=0,cf=0;
 const mr=target-269;let minD=1000,maxD=0,delta=[];
 for(let mu=170;mu<=174;mu++)for(let mv=Math.max(mu,344-mu);mv<=174;mv++){
 const pu=q-mv,pv=q-mu;if(pu<mr-26||pv<mr-26)continue;
 for(let f=0;f<=12;f++){let d=mu+mv-q+f;if(d<0||d>136||mu<d||mv<d)continue;
 for(let C=0;C<=2;C++)for(let tu=0;tu<=slack;tu++)for(let tv=0;tu+tv<=slack;tv++){
 const bu=mr-pu-C+tu,bv=mr-pv-C+tv,h=q+bu+bv+C-(target-78);
 if(h<0||h>66||Math.min(bu,bv)<0||Math.max(bu,bv)>24||bu+bv>48-C*f)continue;
 const su=Math.max(0,bu-12),sv=Math.max(0,bv-12);
 if(mu-d+su*(su-1)/2>66+h||mv-d+sv*(sv-1)/2>66+h)continue;
 if(C>=1&&su+sv+f>24)continue;
 if(!compatibleF(f,su,sv,C,132+2*h-su*(su-1)/2-sv*(sv-1)/2-mu-mv+2*d))continue;
 function alphas(m,t,s){let ans=[];for(let a=0;a<=12;a++){if(m>=173&&!centres[m]?.[a]?.[m-d])continue;if(m+a<179-t||m+a>179||m>(a>=8?168:a===7?171:a===6?173:174)||m-d+a*(a-1)/2>66||s-a>h)continue;ans.push(a)}return ans}
 let au=alphas(mu,tv,su),av=alphas(mv,tu,sv);if(!au.length||!av.length)continue;
 nt++;let hit=false;for(let a of au)for(let b of av){if(mu+mv-2*d>linkCapacity(f,C,bu,bv,a,b,h))continue;if(target+(target-269+tu)+a>404 || target+(target-269+tv)+b>404)continue;hit=true;cf++;}
 if(hit){df++;minD=Math.min(minD,d);maxD=Math.max(maxD,d);if(delta.length<4)delta.push({mu,mv,d,f,C,h,tu,tv,au,av})}
 }}}return {q,nt,df,cf,minD,maxD,delta};
}
for(let q=206;q<=215;q++){const row=subflags(q);if(row.cf!==0)throw Error('surviving aggregate at '+q);console.log(q,row.cf);}
