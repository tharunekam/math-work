'use strict';
function pentagonOneOldKernel(K,hue){
 const {Z,C,X,Y,k,add,sub,mul,scale,plus,minus,times}=K,j=hue+1,d=[C(1),Z,k],line=[times(C(-2),minus(X[j],C(2))),times(C(-2),times(k,Y[j]))],shift=p=>[Z,...p];
 const w=[add(scale(d,X[j]),line),add(scale(d,Y[j]),shift(line))],base=K.K.slice(0,2).map(a=>scale(d,a[0]));
 for(let i=1;i<5;i++){const D=add(scale(w[0],minus(C(2),X[i])),scale(w[1],times(k,minus(Z,Y[i]))));base.push(add(base[hue],scale(D,C(2))));}
 const knownPin=[hue,2,3,4,5],h=[K.K[0][0],K.K[1][0]],maps=[];
 for(let i=0;i<5;i++){maps.push({kind:'pin',i,labels:Array.from({length:5},(_,j)=>{const t=(i-j+5)%5;return t===0?-1:t===1||t===4?0:1;})});}
 for(let a=0;a<5;a++)for(const b of [1,-1])maps.push({kind:'orbit',a,b,labels:Array.from({length:5},(_,i)=>knownPin[(b*(i-a)+10)%5])});
 const candidates=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){
 const A=times(C(2),minus(X[j],X[i])),B=times(C(2),times(k,minus(Y[j],Y[i]))),C1=times(C(2),minus(X[l],X[i])),D=times(C(2),times(k,minus(Y[l],Y[i]))),det=minus(times(A,D),times(B,C1)),cn=K.conj(det),norm=times(det,cn),den=norm[0]<0n?-norm[0]:norm[0],b=norm[0]<0n?minus(Z,cn):cn;
 for(let m=0;m<6;m++)for(let n=0;n<6;n++)for(let o=0;o<6;o++){const id=[i,j,l,m,n,o];if(maps.some(z=>z.labels[i]===m&&z.labels[j]===n&&z.labels[l]===o))continue;
  const a1=sub(base[m],base[n]),a2=sub(base[m],base[o]),xy=[scale(sub(scale(a1,D),scale(a2,B)),b),scale(sub(scale(a2,A),scale(a1,C1)),b)],dd=scale(d,C(den)),pin=[scale(dd,X[i]),scale(dd,Y[i])],rad=sub(K.distance(xy,pin),mul(base[m],scale(d,C(den*den))));candidates.push({id,xy,den,rad});
 }}
 return {d,w,base,candidates,maps};
}
module.exports={pentagonOneOldKernel};
