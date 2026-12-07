/* Independent fixed-point checker for an open pair of signed native tables. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum{N=2187,F=3481,COUNT=N*F};
static uint32_t ids[COUNT],parent[COUNT];
static unsigned char known[COUNT],done[COUNT],rank_[COUNT];
static int field[81][81],neg[N],signs[N];
static uint32_t root(uint32_t x){
    uint32_t a=x;while(a!=parent[a])a=parent[a];
    while(x!=a){uint32_t next=parent[x];parent[x]=a;x=next;}return a;
}
static int add(int x,int y){return field[x%81][y%81]+81*field[x/81][y/81];}
static void read_exact(const char *path,void *dest,size_t count){
    FILE *f=fopen(path,"rb");if(!f||fread(dest,1,count,f)!=count||fgetc(f)!=EOF)exit(2);fclose(f);
}
static int u16(const unsigned char *b){return b[0]+256*b[1];}
int main(int argc,char**argv){
    if(argc!=6)return 2;int left=atoi(argv[1]),right=atoi(argv[2]);
    for(int x=0;x<81;x++)for(int y=0;y<81;y++)for(int p=1;p<81;p*=3)field[x][y]+=(x/p+y/p)%3*p;
    for(int x=0;x<N;x++)neg[x]=add(x,x);
    for(int i=0;i<N;i++)signs[i]=-1;
    FILE* orig=fopen("native-initial.txt","r");int d,t;
    if(!orig)return 2;while(fscanf(orig,"%d %d",&d,&t)==2)signs[d]=t;fclose(orig);
    FILE* bank=fopen("native.bin","rb");if(!bank)return 2;unsigned char row[55];int rows=0;
    while(fread(row,1,55,bank)==55){
        if(!((row[0]==19&&u16(row+1)==left)||(row[0]==33&&u16(row+1)==right)))continue;
        rows++;
        for(int j=3;j<55;j+=4){int a=u16(row+j),s=u16(row+j+2);if(signs[a]>=0&&signs[a]!=s)return 2;signs[a]=s;}
    }
    fclose(bank);if(rows!=2)return 2;
    read_exact("export.groups",ids,sizeof ids);read_exact("physical-6118.bin",done,sizeof done);
    for(int i=0;i<COUNT;i++){parent[i]=i;known[ids[i]]|=done[i];}
    memset(done,0,sizeof done);
    int pairs[N][2],num=0;for(int i=0;i<N;i++)if(signs[i]>=0){pairs[num][0]=i;pairs[num++][1]=signs[i];}
    /* Each previously established new translated equality identifies all 2187
       incidences. Its common points and applicable signed noncollinearity are
       checked against the first, independently saturated assignment. */
    uint8_t *prior=malloc(COUNT);if(!prior)return 2;read_exact(argv[4],prior,COUNT);
    FILE *relations=fopen(argv[5],"r");if(!relations)return 2;
    char line[512];int nrelations=0;unsigned long long equality_unions=0;
    while(fgets(line,sizeof line,relations)){
        char *p=line;int values[9];for(int j=0;j<5;j++){char* end;values[j]=strtol(p,&end,10);if(end==p)return 2;p=end;}
        int f=values[0],g=values[1],off=values[2],how=values[3],axis_needed=values[4];
        if(f<0||f>=F||g<0||g>=F||off<0||off>=N||(f==g&&!off)||(how!=3&&how!=4))return 2;
        int common[4];for(int j=0;j<how;j++){
            char *end;int x=strtol(p,&end,10);if(end==p||x<0||x>=N)return 2;p=end;common[j]=x;
            if(prior[f*N+x]!=1||prior[g*N+add(x,neg[off])]!=1)return 2;
            for(int k=0;k<j;k++)if(common[k]==x)return 2;
        }
        if(how==3){
            int sum=add(common[0],add(common[1],common[2])),seen=0;
            for(int j=0;j<3;j++){int v=add(common[j],neg[common[(j+1)%3]]);
                int a=v<neg[v]?v:neg[v];if(a==axis_needed&&signs[a]>=0&&signs[a]!=sum)seen=1;}
            if(!seen)return 2;
        }
        nrelations++;
        for(int x=0;x<N;x++){
            int y=add(x,neg[off]);uint32_t a=root(ids[f*N+x]),b=root(ids[g*N+y]);if(a==b)continue;
            if(rank_[a]<rank_[b]){uint32_t k=a;a=b;b=k;}
            if(rank_[a]==rank_[b])rank_[a]++;parent[b]=a;known[a]|=known[b];equality_unions++;
            if(known[a]==3){printf("geometric class contradiction, relation %d, f=%d g=%d shift=%d x=%d\n",nrelations,f,g,off,x);return 3;}
        }
    }
    fclose(relations);
    printf("replayed %d compulsory plane equations, %llu new class unions\n",nrelations,equality_unions);
    int changed=1,waves=0;unsigned long long added=0;
    while(changed){
        changed=0;waves++;
        /* Reverse the producer's scan order while computing the same monotone fixed point. */
        for(int cell=COUNT-1;cell>=0;cell--){
            if(done[cell]||known[root(ids[cell])]!=1)continue;done[cell]=1;changed=1;added++;
            int f=cell/N,x=cell%N;
            for(int k=num-1;k>=0;k--)for(int sgn=0;sgn<2;sgn++){
                int axis=pairs[k][0],total=pairs[k][1];
                int y=add(x,sgn?axis:neg[axis]),z=add(total,neg[add(x,y)]);
                if(y>=z)continue;
                uint32_t a=root(ids[f*N+y]),b=root(ids[f*N+z]);if(a==b)continue;
                if(rank_[a]<rank_[b]){uint32_t swap=a;a=b;b=swap;}
                if(rank_[a]==rank_[b])rank_[a]++;
                parent[b]=a;known[a]|=known[b];
                if(known[a]==3){printf("opposite marked values\n");return 3;}
            }
        }
    }
    for(int f=0;f<F;f++){
        int positives=0;for(int x=0;x<N;x++){int i=f*N+x;done[i]=known[root(ids[i])];positives+=done[i]==1;}
        if(positives>27){printf("capacity exceeded\n");return 4;}
    }
    int more_inside=0,more_outside=0;for(int i=0;i<COUNT;i++){
        if(prior[i] && prior[i]!=done[i])return 2;
        if(!prior[i] && done[i]==1)more_inside++;
        if(!prior[i] && done[i]==2)more_outside++;
    }
    printf("additional inside %d, additional outside %d\n",more_inside,more_outside);
    free(prior);
    FILE *out=fopen(argv[3],"wb");if(!out||fwrite(done,1,sizeof done,out)!=sizeof done||fclose(out))return 2;
    printf("fixed point, %d reverse waves and %llu positive anchors\n",waves,added);
    return 0;
}
