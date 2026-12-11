# Relecture de la borne de Peng

> Cette note porte sur le premier profil rationnel. La [variante à couronne lisse](README.md#la-couronne-lisse) et son [manuscrit](output/pdf/photon-ring.pdf) traitent séparément le cas où toutes les violations sont localisées loin de l’orbite.

**11 décembre 2026 · [Profil rationnel examiné](NOTE.md)**

La famille contredit [l’équation (19) de Peng, v1, page 4](https://arxiv.org/pdf/2612.07848v1#page=4) sous sa lecture littérale. L’hypothèse porte sur la densité comobile **sur l’orbite**. Le modèle a une source effective anisotrope qui satisfait les conditions d’énergie usuelles sur l’orbite et les viole ailleurs. La preuve ne décrit pas une matière dont on aurait établi la réalisation ou la stabilité physique.

Deux relecteurs IA ont examiné séparément la géométrie causale et la matière. Une vérification supplémentaire a porté sur les sources Lean et les calculs symboliques. Ce travail ne constitue pas une expertise scientifique externe.

## 1. Matière et conditions d’énergie

Le rayon aréal est $r$, l’horizon extérieur est à 9 et l’orbite à 15. Toutes les composantes de pression et de densité du code incluent $8\pi$. Dans ce tableau, $p_\perp$ désigne l’une des deux pressions tangentielles.

| Rayon | Constat vérifié |
|---|---|
| $r=15$, tout $b>0$ | $8\pi(\rho,p_r,p_\perp)=(1,-1,1)/1125$. Les conditions nulle, faible, dominante et forte sont toutes satisfaites. La condition nulle radiale est à égalité. |
| $r=29/2$, tout $b>11/4$ | **Nouveau contrôle.** $\rho+p_\perp<0$. Il existe donc aussi une violation entre l’horizon et l’orbite pour chaque membre qui contredit la borne. |
| Tout $r>15$, tout $b>0$ | $\rho+p_r<0$. Les quatre conditions échouent à chaque rayon, bien que la densité statique reste positive. |

Le résultat intérieur donne un point précis. Il ne classe pas tout l’intervalle $9<r<15$. Pour $b=4$, les valeurs témoins sont

$$
8\pi(\rho+p_\perp)(29/2)=-\frac{304101593696}{1341096015249},
\qquad
8\pi(\rho+p_r)(16)=-\frac{77}{3072}.
$$

Ces valeurs ont été recoupées en calcul rationnel par le tenseur d’Einstein et par l’équation de conservation anisotrope
$p_\perp=p_r+\frac r2[p_r'+(\rho+p_r)A'/(2A)]$.
Le [certificat complémentaire](RelecturePeng.lean) vérifie le signe intérieur en fonction de $b$ et le relie aux deux autres résultats par le théorème **PengReview.simultaneous**.

**Quelle densité ?** Dans la métrique de la [note](NOTE.md), la [masse de Misner–Sharp, équation (4)](https://arxiv.org/pdf/gr-qc/9408002#page=4) est $m=r(1-F)/2$. On a $m'(15)=1/10$ et $m'=4\pi r^2\rho$. Substituer $A$ à $F$ donnerait une dérivée $(1-4b)/10$ sur l’orbite. Cette autre fonction ne mesure pas la densité comobile dans une métrique à deux fonctions indépendantes. La contraction avec tout vecteur unitaire temporel est positive sur l’orbite, même en cas de non-unicité du repère propre.

**Quelle hypothèse changerait le verdict ?** Pour une métrique statique sphérique $A=FH$ avec $F,H>0$ à partir du rayon $R>0$, $H(\infty)=1$ et $F(R)\le1$ (masse de Misner–Sharp non négative en $R$), la condition nulle radiale sur tout $r>R$ entraîne $H'\ge0$ par [les équations (2.2) de Yang et Lü](https://arxiv.org/pdf/2001.00027#page=4). Ainsi $H(R)\le1$ et $1/\sqrt{F(R)H(R)}\ge1$. **PengReview.exterior_condition_suffices** vérifie cette implication avec les hypothèses de régularité explicites. Elle donne une condition suffisante dans ce cadre statique. Elle ne s’étend pas ici à la rotation générale.

Le résultat statique de [Peng, équations (6) à (8)](https://arxiv.org/pdf/2612.07848v1#page=2) impose $A=F$ et reste intact. L’article de [Walia, Georgiev et Chan, version du 3 novembre, page 3](https://arxiv.org/pdf/2607.11840#page=3) distingue la pression locale et la matière extérieure dans le rayon de l’ombre. Il avance aussi une borne à partir de la condition faible sur la sphère instable. Une interprétation purement locale de cette dernière borne se heurte au même exemple, puisque le rapport rayon de l’ombre sur rayon aréal vaut ici $T_{\min}/L_{\rm ph}$. Cette référence ne valide donc pas indépendamment notre conclusion.

## 2. Horizon, orbite et sens de la période

- **Horizon.** Avec la définition relative au [bout asymptotique choisi, équation (1.13)](https://arxiv.org/pdf/gr-qc/0201053#page=11), le raisonnement du §2 de la note tient. Pour une tangente future causale, le signe de $g(X,N+K)$ et $g(X,X)\le0$ donnent $\dot v\ge0$ et $\dot r\le (F\sqrt H/2)\dot v$. Le nouveau théorème **PengReview.no_exit_from_metric** établit ces inégalités à partir des expressions scalaires de la métrique, puis applique la barrière différentielle de **Peng.no_exit**. Il ne divise pas par $\dot v$.
- **Réciproque.** Les rayons sortants à $u$ et angles constants atteignent $x=1/r=0$ dans le prolongement conforme. À cette frontière, la normale conforme vaut $\partial_u$ et sa norme au carré est $x^2 F=0$. L’intégrale de $\sqrt H/E$ vers l’infini diverge pour $E>0$. Le passé causal de cet infini nul futur dans l’espace-temps choisi est exactement $r>9$. La racine intérieure $r=5$ ne modifie pas cette conclusion. Cette identification globale et le passage aux courbes localement lipschitziennes relèvent de la preuve écrite.
- **Minimum.** Il concerne les orbites circulaires de photons et les tours équatoriaux centrés sur le trou noir. Une géodésique circulaire non radiale est un grand cercle par symétrie sphérique. Les dérivées de $F/r^2$ et de $H$ ont le même signe de part et d’autre de 15 dans l’extérieur. Ainsi 15 est l’unique rayon photonique extérieur. Étendre le minimum à tous les petits cercles forcés à une latitude arbitraire serait incorrect.
- **Temps.** Deux signaux radiaux émis du même point spatial à un tour d’intervalle arrivent avec le même écart de temps de Killing. À un rayon d’observation $R$, l’écart de temps propre vaut $\sqrt{A(R)}\Delta t$, qui tend vers $\Delta t$ à l’infini. Localement, sur l’orbite, la vitesse mesurée reste $c$.

## 3. Ce que les outils ont contrôlé

Les six modules du projet ont été recompilés à partir d’une archive du commit examiné avec Lean 4.24.0, les neuf dépendances verrouillées et sans réutiliser les objets compilés du projet. Les douze théorèmes audités et quinze contrôles SymPy ont réussi. Le calcul de Ricci part des symboles de Christoffel dans SymPy. Lean travaille à partir des composantes réduites de Ricci déclarées dans [Matter.lean](Peng/Matter.lean). La construction de la variété, le prolongement conforme et la traduction exacte de l’article ne sont pas formalisés de bout en bout.

Les trois contrôles complémentaires ont été vérifiés avec les seuls axiomes usuels de Lean, comme les douze théorèmes initiaux. Pour reproduire la vérification depuis la racine, après installation des dépendances indiquées dans le [README](README.md), exécuter les deux commandes suivantes.

```sh
./verify.sh
lake env lean -DwarningAsError=true RelecturePeng.lean
```
