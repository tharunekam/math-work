#include <flint/fmpz.h>
#include <flint/fmpz_mod.h>
#include <flint/fmpz_mod_poly.h>
#include <flint/fmpz_vec.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

static void print_hit(const fmpz_t r, ulong stride, int sign, ulong lo, ulong hi) {
    fmpz_t x,g;
    fmpz_init(x); fmpz_init(g);
    for(ulong i=lo;i<=hi;i++){
        ulong n=sign<0?stride*i-1:stride*i+1;
        fmpz_set_ui(x,n); fmpz_gcd(g,r,x);
        if(!fmpz_is_one(g)){printf("hit %d %lu %lu ",sign,i,n);fmpz_print(g);puts("");}
    }
    fmpz_clear(x); fmpz_clear(g);
}

static void evaluate(const fmpz_mod_poly_t poly, const fmpz_t r, ulong h, ulong limit,
                     ulong width, int sign, const fmpz_mod_ctx_t ctx) {
    ulong stride=sign<0?h:2*h, count=sign<0?(limit+1)/stride:(limit-1)/stride;
    slong blocks=(slong)(count/width);
    fmpz_t step,base,power,product,tail,g,temp;
    fmpz_init(step);fmpz_init(base);fmpz_init(power);fmpz_init(product);
    fmpz_init(tail);fmpz_init(g);fmpz_init(temp);
    fmpz_set_ui(step,stride);
    if(!fmpz_invmod(base,step,r)){fputs("Nonunit progression stride\n",stderr);exit(2);}
    if(sign<0)fmpz_mod_neg(base,base,ctx);
    fmpz* points=_fmpz_vec_init(blocks);
    fmpz* values=_fmpz_vec_init(blocks);
    for(slong i=0;i<blocks;i++)fmpz_mod_add_ui(points+i,base,(ulong)i*width,ctx);
    if(blocks)fmpz_mod_poly_evaluate_fmpz_vec_fast(values,poly,points,blocks,ctx);
    fmpz_one(product);
    for(slong i=0;i<blocks;i++){
        fmpz_mod_mul(product,product,values+i,ctx);
        fmpz_gcd(g,r,values+i);
        if(!fmpz_is_one(g))print_hit(r,stride,sign,(ulong)i*width+1,(ulong)(i+1)*width);
    }
    fmpz_powm_ui(power,step,(ulong)blocks*width,r);
    fmpz_mod_mul(product,product,power,ctx);
    fmpz_one(tail);
    for(ulong i=(ulong)blocks*width+1;i<=count;i++){
        fmpz_set_ui(temp,sign<0?stride*i-1:stride*i+1);
        fmpz_mod_mul(tail,tail,temp,ctx);
    }
    fmpz_gcd(g,r,tail);
    if(!fmpz_is_one(g))print_hit(r,stride,sign,(ulong)blocks*width+1,count);
    fmpz_mod_mul(product,product,tail,ctx);
    fmpz_gcd(g,r,product);
    printf("progression %d %lu %lu ",sign,count,limit);fmpz_print(product);putchar(' ');fmpz_print(g);puts("");
    _fmpz_vec_clear(points,blocks);_fmpz_vec_clear(values,blocks);
    fmpz_clear(step);fmpz_clear(base);fmpz_clear(power);fmpz_clear(product);
    fmpz_clear(tail);fmpz_clear(g);fmpz_clear(temp);
}

int main(int argc,char**argv){
    if(argc!=5)return 2;
    ulong h=strtoul(argv[1],NULL,10), multiplier=strtoul(argv[2],NULL,10), width=strtoul(argv[4],NULL,10);
    if(h<2||multiplier<2||h>(ULONG_MAX/2-1)/multiplier||width<1||width>262144)return 2;
    fmpz_t r;
    fmpz_init(r);if(fmpz_set_str(r,argv[3],10)||fmpz_cmp_ui(r,2)<0)return 2;
    fmpz_mod_ctx_t ctx;fmpz_mod_ctx_init(ctx,r);
    fmpz* roots=_fmpz_vec_init(width);
    for(ulong j=0;j<width;j++){fmpz_set_si(roots+j,-(slong)(j+1));fmpz_mod(roots+j,roots+j,r);}
    fmpz_mod_poly_t poly;fmpz_mod_poly_init(poly,ctx);
    fmpz_mod_poly_product_roots_fmpz_vec(poly,roots,(slong)width,ctx);
    _fmpz_vec_clear(roots,(slong)width);
    evaluate(poly,r,h,h*multiplier,width,-1,ctx);
    evaluate(poly,r,h,h*multiplier,width,1,ctx);
    fmpz_mod_poly_clear(poly,ctx);fmpz_mod_ctx_clear(ctx);fmpz_clear(r);
    return 0;
}
