// 11: Case A/B exhaustiveness for d1=5 (all 109,221,651 5D subspaces of Alt5(F2)). Expected: constRank4=129024 withRank2=868 containsStar=868 rank2_no_star=0
// All 5D subspaces of Alt5(F2): test "kernel bijection": exists injective choice u_b in ker A(b)\0 over the 31 nonzero b
// (forced to be a bijection onto F2^5\0). Classify passers by #rank2 and star containment.
#include <stdio.h>
#include <stdint.h>
static int pr[10][2]; static uint32_t kmask[1024]; static int rk2[1024];
static uint64_t starset[31][16];
static int match_to[32], seen_mark[32], stamp; static uint32_t adj[32];
static int try_(int b){ uint32_t m=adj[b]; while(m){int u=__builtin_ctz(m); m&=m-1; if(seen_mark[u]==stamp) continue; seen_mark[u]=stamp; if(match_to[u]<0||try_(match_to[u])){match_to[u]=b;return 1;}} return 0;}
int main(){ int k=0; for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){pr[k][0]=i;pr[k][1]=j;k++;}
  for(int m=0;m<1024;m++){ int r[5]={0}; for(int t=0;t<10;t++) if(m>>t&1){r[pr[t][0]]|=1<<pr[t][1]; r[pr[t][1]]|=1<<pr[t][0];}
    uint32_t km=0; int c=0; for(int v=1;v<32;v++){int ok=1; for(int i=0;i<5;i++) if(__builtin_parity(r[i]&v)){ok=0;break;} if(ok){km|=1u<<v;c++;}}
    kmask[m]=km; rk2[m]=(c==7); }
  for(int v=1;v<32;v++) for(int w=0;w<32;w++){ int m=0,kk=0; for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){ m|=(((v>>i&1)&(w>>j&1))^((v>>j&1)&(w>>i&1)))<<kk; kk++;} starset[v-1][m>>6]|=1ULL<<(m&63);}
  long pass_cr4=0, pass_r2=0, pass_r2_15=0, pass_r2_star=0, pass_r2_other=0;
  for(int piv=0;piv<1024;piv++){ if(__builtin_popcount(piv)!=5) continue;
    int pc[5],np=0; for(int c=0;c<10;c++) if(piv>>c&1) pc[np++]=c;
    int fpos[50][2],nf=0; for(int i=0;i<5;i++) for(int c=pc[i]+1;c<10;c++) if(!(piv>>c&1)){fpos[nf][0]=i;fpos[nf][1]=c;nf++;}
    for(long f=0; f<(1L<<nf); f++){ int b[5]; for(int i=0;i<5;i++) b[i]=1<<pc[i];
      for(int t=0;t<nf;t++) if(f>>t&1) b[fpos[t][0]]|=1<<fpos[t][1];
      int el[32]; int c2=0, zero=0; uint32_t forced=0; int dup=0;
      for(int s=1;s<32;s++){ int x=0; for(int i=0;i<5;i++) if(s>>i&1) x^=b[i]; el[s]=x; if(x==0) zero=1; c2+=rk2[x];
        if(!rk2[x]){ uint32_t km=kmask[x]; if(forced&km) dup=1; forced|=km; } }
      if(zero||dup) continue;
      int ok=1;
      if(c2){ for(int u=0;u<32;u++) match_to[u]=-1; int cnt=0;
        for(int s=1;s<32;s++) if(rk2[el[s]]){ adj[s]=kmask[el[s]]&~forced; stamp++; if(!try_(s)){ok=0;break;} cnt++; } }
      if(!ok) continue;
      if(!c2){pass_cr4++;continue;}
      pass_r2++; if(c2==15) pass_r2_15++;
      int hs=0; for(int v=0;v<31&&!hs;v++){ int cnt=0; for(int s=1;s<32;s++) if(starset[v][el[s]>>6]>>(el[s]&63)&1) cnt++; if(cnt==15) hs=1;}
      if(hs) pass_r2_star++; else pass_r2_other++;
    } }
  printf("bijection-passers: constRank4=%ld  withRank2=%ld (exactly15rk2=%ld, containsStar=%ld, rank2_no_star=%ld)\n",pass_cr4,pass_r2,pass_r2_15,pass_r2_star,pass_r2_other);
}
