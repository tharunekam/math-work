/** Two conjugate third-root diagonal characters of both unfinished holes.
 * An oblong with k=1 mod 3 contributes an independently rotatable negative
 * cube root on each character; all other oblongs contribute zero.
 */
export function twoHoleDiagonal(sizes){
 const powers=[[1,0],[0,1],[-1,-1]],stats={calls:0,rejected:0};
 function score(x,y,w,h){
   const out=[0,0,0,0];
   for(let dx=0;dx<w%3;dx++)for(let dy=0;dy<h%3;dy++)for(let s=0;s<2;s++){
     const r=(x+dx+(s?-1:1)*(y+dy))%3,p=powers[(r+3)%3];out[2*s]+=p[0];out[2*s+1]+=p[1];
   }
   return out;
 }
 const residual=sizes.map(([w,h])=>score(0,0,w,h));
 function move(which,x,y,w,h,sign){
   if(w%3===0||h%3===0)return;
   const a=score(x,y,w,h),v=residual[which];for(let i=0;i<4;i++)v[i]+=sign*a[i];
 }
 function test(total,forced){
   stats.calls++;
   function minimum(a,b){return 3*Math.max(0,a,b)-a-b;}
   let need=0;
   for(let k=0;k<2;k++){
     const [a,b,c,d]=residual[k],left=minimum(a,b),right=minimum(c,d);
     if((left-right)%3!==0){stats.rejected++;return false;}
     const base=Math.max(left,right),lower=Math.max(forced[k],base);
     need+=lower+(3-(lower-base)%3)%3;
   }
   const ok=need<=total&&(total-need)%3===0;
   if(!ok)stats.rejected++;return ok;
 }
 return {move,test,stats};
}
