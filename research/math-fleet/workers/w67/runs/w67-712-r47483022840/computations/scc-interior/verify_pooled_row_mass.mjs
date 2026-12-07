import { readFileSync } from "node:fs";

function replayRows(domain,code,largeCount=0,smallCount=0) {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("A rational denominator was not positive");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);

const sq=x=>mul(x,x),four=rat(4),eight=rat(8),nine=rat(9),L=rat(16,25);
const mid=(a,b)=>div(add(a,b),two),gapSq=(x,y)=>cmp(x,zero)>0?sq(x):cmp(y,zero)<0?sq(y):zero;
const scale=(x,y)=>mul(rat(x),y),oneMinus=x=>sub(one,x);
const weights=[zero,rat(1,4),half,rat(3,4),one],cLambda=oneMinus(L),co=mul(nine,sq(L));
function upper(q){
 const [[a,A],[b,BB],[z,Z],[r,R],[t,T]]=q,B=min(BB,A);
 if(cmp(b,A)>0)return null;
 const lo=max(zero,add(sub(mul(sub(a,one),sub(b,one)),one),z)),hi=add(sub(mul(sub(A,one),sub(B,one)),one),Z);
 if(cmp(hi,zero)<0)return null;
 const za=mul(z,r),ZA=mul(Z,R),zb=mul(z,oneMinus(R)),ZB=mul(Z,oneMinus(r));
 const cap=x=>max(zero,min(one,sub(two,div(two,mul(three,x))))); 
 const da=div(za,A),DA=cap(R),db=div(zb,B),DB=cap(oneMinus(r));
 if(cmp(da,DA)>0||cmp(db,DB)>0)return null;
 const c=add(L,mul(cLambda,A)),cl=add(L,mul(cLambda,a));
 const cross=mul(sq(lo),min(mul(t,oneMinus(t)),mul(T,oneMinus(T))));
 function row(a,A,b,B,za,ZA,zb,ZB,ta,TA,dbHi,m){
  const base=add(mul(sub(a,one),za),ta);
  const l0lo=add(oneMinus(Z),div(add(base,zb),A));
  const l0hi=add(oneMinus(z),div(add(add(mul(sub(A,one),ZA),TA),ZB),a));
  const ll=add(oneMinus(Z),div(add(base,mul(zb,oneMinus(dbHi))),A));
  const pos=add(mul(two,mul(Z,c)),mul(mul(two,A),mul(sub(B,one),TA)));
  const neg=add(mul(mul(four,m),sq(l0lo)),mul(two,gapSq(sub(ta,ZA),sub(TA,za))));
  return {base:sub(pos,neg),own:sub(mul(two,A),mul(three,cl)),other:sub(div(mul(mul(eight,m),l0hi),a),mul(three,cl)),
   curve:div(mul(mul(four,m),zb),sq(A)),win:mul(two,a),wop:div(mul(mul(eight,m),ll),A)};
 }
 const large=largeCount?rat(largeCount,largeCount-1):one,small=smallCount?rat(smallCount,smallCount-1):one;
 const X=row(a,A,b,B,za,ZA,zb,ZB,mul(lo,t),mul(hi,T),DB,large);
 const Y=row(b,B,a,A,zb,ZB,za,ZA,mul(lo,oneMinus(T)),mul(hi,oneMinus(t)),DA,small);
 const mix=(u,v,w)=>add(mul(w,u),mul(oneMinus(w),v));
 function allowance(p,q,zl,zh,dl,dh){const d=max(dl,min(dh,div(p,mul(two,q)))),k=mul(d,sub(p,mul(q,d)));
  return mul(cmp(k,zero)<0?zl:zh,k);}
 return min(...weights.map(w=>{
  const W=oneMinus(w),ca=mix(X.win,Y.wop,w),cb=mix(X.wop,Y.win,w),pa=div(mul(co,sub(A,one)),cb),pb=div(mul(co,sub(B,one)),ca);
  const eta=min(div(ca,sub(A,one)),div(cb,sub(B,one)));
  const quad=(cmp(w,zero)>0&&cmp(w,one)<0)?div(mul(four,sq(cross)),
    add(div(sq(mul(A,sub(B,one))),mul(w,large)),div(sq(mul(B,sub(A,one))),mul(W,small)))):zero;
  const aPart=allowance(add(mix(X.own,Y.other,w),pa),add(pa,mul(W,Y.curve)),za,ZA,da,DA);
  const bPart=allowance(add(mix(X.other,Y.own,w),pb),add(pb,mul(w,X.curve)),zb,ZB,db,DB);
  return add(sub(sub(mix(X.base,Y.base,w),mul(eta,cross)),quad),add(aPart,bPart));
 }));
}
const maxA=rat(...domain[0]),maxB=rat(...domain[1]),minB=add(one,div(half,sub(maxA,one)));
const root=[[rat(23,10),maxA],[minB,maxB],[zero,half],[third,rat(2,3)],[zero,one]];
let cursor=0,empty=0,leaves=0,maxDepth=0,gap=null;
function visit(box,level){if(cursor>=code.length)throw Error("truncated");let token=code[cursor++];maxDepth=Math.max(maxDepth,level);
 if(token==="."){leaves++;const s=upper(box);if(s===null){empty++;return;}if(cmp(s,zero)>=0)throw Error("nonnegative upper bound on leaf "+leaves);
   gap=gap===null?neg(s):min(gap,neg(s));return;}
 if(!["0","1","2","3","4"].includes(token))throw Error("invalid split");
 const i=Number(token),v=mid(...box[i]),l=box.slice(),r=box.slice();l[i]=[box[i][0],v];r[i]=[v,box[i][1]];visit(l,level+1);visit(r,level+1);}
visit(root,0);if(cursor!==code.length||2*leaves-1!==cursor||gap===null)throw Error("incomplete tree");
return {largerMassUpper:domain[0].join("/"),smallerMassUpper:domain[1].join("/"),nodes:cursor,leaves,empty,maxDepth,minimumGap:gap.map(String)};
}

function unpack(obj){const {unique,root,path}=obj,a='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let bytes=[],buf=0,nb=0;for(const ch of path.replace(/=+$/,'')){let v=a.indexOf(ch);if(v<0)throw Error('invalid alphabet');buf=(buf<<6)|v;nb+=6;if(nb>=8){nb-=8;bytes.push((buf>>>nb)&255);}}let c=0;function number(){let shift=0,s=0;while(1){if(c>=bytes.length||shift>49)throw Error("invalid varint");let b=bytes[c++];s+=(b&127)*2**shift;if(b<128)return s;shift+=7;}}let nodes=[[-1,0,0]];for(let i=1;i<=unique;i++){let x=number(),r=number(),l=Math.floor(x/5);if(l>=i||r>=i)throw Error("dictionary forward reference");nodes.push([x%5,l,r]);}if(number()!==root||c!==bytes.length||root<1||root>unique)throw Error('invalid compressed tree root');let text=[];function walk(i){if(!i){text.push('.');return;}const [a,l,r]=nodes[i];text.push(String(a));walk(l);walk(r);}walk(root);return text.join('')}

const file=process.argv[2]||"pooled_row_mass_trees.json";
const trees=JSON.parse(readFileSync(new URL(file,import.meta.url),"utf8"));
console.log(JSON.stringify(trees.map(t=>replayRows(t.domain,unpack(t.dictionary),t.large,t.small)),null,2));
