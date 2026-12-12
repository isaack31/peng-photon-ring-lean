# Période des photons et couronne de matière éloignée

[English](README.md) · [Article en anglais](output/pdf/photon-ring.pdf) · [Note comparative](output/pdf/comparison-fr.pdf) · [Archive du logiciel](https://doi.org/10.5281/zenodo.25117553) · [Certificats Lean](Peng.lean) · [Contre-expertise physique](EXPERTISE.md) · [Antériorités](ANTERIORITES.md)

**Résultat proposé.** La [conjecture (19) de Peng, p. 4, v1 du 4 décembre 2026](https://arxiv.org/pdf/2612.07848v1#page=4) demande si une densité comobile non négative sur l’orbite suffit à garantir $T_{\min}\ge L_{\rm ph}$. Sous cette lecture littérale, la réponse est négative. L’exemple est statique et sphérique à deux fonctions indépendantes. Les résultats pour la sous-classe à une fonction, Kerr–Newman et Gürses–Gürsey restent intacts.

## La couronne lisse

On fixe la masse ADM à 7, l’horizon à 9 et l’unique rayon photonique extérieur à 15. Pour tout $b>0$, toute position $R>15$ et toute largeur en rayon aréal $d>0$, la famille donne

$$
\frac{T_{\min}}{L_{\rm ph}}=\sqrt{\frac{15}{4(1+b)}}.
$$

À $b=4$, le résultat exact est $\sqrt{3}/2$. On peut le rendre arbitrairement petit, uniformément en $R,d$. La période utilise l’horloge normalisée à l’infini et la circonférence est propre à l’orbite. La vitesse locale de la lumière reste égale à 1.

| Région extérieure | Matière effective |
|---|---|
| $9<r\le R$ et $r\ge R+d$ | Tenseur de Maxwell. Les conditions nulle, faible, dominante et forte sont toutes satisfaites, bords compris. |
| $R<r<R+d$ | La densité statique reste positive. La pression radiale vérifie $\rho+p_r<0$, donc les quatre conditions échouent. |

Le profil se raccorde à tous les ordres. Un changement constant d’échelle du temps ne supprime pas le décalage entre les deux régions. La couronne peut se trouver arbitrairement loin. Il n’existe ici aucune preuve d’une réalisation microscopique stable des pressions supplémentaires. L’hypothèse nulle radiale sur tout l’extérieur de l’orbite rétablit la borne si la masse de Misner–Sharp est non négative à l’orbite.

## Ce que Lean vérifie

Le [certificat principal](Peng.lean#L171) lie toutes les conclusions aux mêmes paramètres. `Peng.Verified.counterexample` donne le cas $b=4$ et `Peng.Verified.arbitrarily_small` la famille uniforme en $R,d$. Les hypothèses sur les paramètres sont $b>0$, $R>15$ et $d>0$. La preuve n’utilise aucun résultat calculé par Python.

| Conclusion | Preuve |
|---|---|
| Profil lisse, décroissance, raccords et réduction sphérique | [Profil](Peng/ShellProfile.lean) · [Matière](Peng/ShellMatter.lean) · [Potentiel](Peng/Shell.lean) |
| Dans la carte statique $r>9$, $\sin\theta\ne0$, dérivées de la métrique, inverse, 64 symboles de Christoffel et 16 composantes mixtes de Ricci et d’Einstein | [Métrique](Peng/Chart.lean) · [Connexion](Peng/Connection.lean) · [Courbure](Peng/Ricci.lean) |
| Observateur statique unitaire et vecteur propre, densité positive pour tout observateur unitaire sur les plateaux, vecteur nul explicite de contraction négative dans la couronne | [Observateurs](Peng/Observers.lean) |
| Cercle géodésique nul à 15, retour à la même direction après un tour et minimum atteint sur les parcours équatoriaux extérieurs absolument continus paramétrés par le temps statique, même à rayon variable | [Orbite](Peng/Orbit.lean) · [Sphère et changement de carte](Peng/Overlap.lean) · [Durée minimale](Peng/Winding.lean) |
| Cône futur, non-franchissement pour les courbes localement absolument continues, existence de rayons sortants de paramètre affine futur illimité | [Causalité](Peng/Causal.lean) · [Rayons](Peng/Escape.lean) |
| Raccord conforme, bord nul à $x=1/r=0$, plongement ouvert du modèle entier, passé du bord égal à $r>9$ et frontière égale à $r=9$ | [Métrique conforme](Peng/Conformal.lean) · [Courbes et topologie](Peng/Global.lean) · [Plongement et horizon](Peng/Completion.lean) |

La construction est en coordonnées sur $\mathbb R_v\times(0,\infty)_r\times S^2$. Une courbe causale est localement absolument continue et respecte le cône futur presque partout. Pour atteindre le bord choisi, elle doit converger dans l’espace ambiant vers une direction et un temps retardé finis à $x=0$. La preuve établit l’équivalence entre ce critère et l’arrivée à la frontière de l’image du plongement. Elle ne classe pas tous les prolongements de l’espace-temps.

Les composantes de `Stress` incluent $8\pi$. Les formules réduites sont toujours des définitions, et [`metric_einstein`](Peng/Ricci.lean#L166) montre qu’elles coïncident avec la contraction de la courbure calculée depuis la métrique de la couronne. La preuve du tenseur porte sur la carte statique hors axe. La rotation des plans par symétrie, le cadre abstrait des variétés lorentziennes, l’interprétation physique, et les estimations intégrales restent dans le [texte](paper/photon-ring.tex). [SymPy](check_geometry.py) contrôle indépendamment plusieurs calculs, dont le tenseur en coordonnées entrantes et la décomposition de Maxwell.

La [première famille rationnelle](NOTE.md) et sa [relecture](RELECTURE.md) sont conservées pour comparaison. Le défaut en $r=14{,}5$ et la violation à tout $r>15$ concernent cette première famille. La couronne remplace entièrement son profil temporel.

## Comparaison avec les métriques de 2016

Les deux familles admettent un rapport arbitrairement petit. À masse fixée, la famille conforme augmente la circonférence à période constante. La couronne réduit la période à circonférence constante. Elle maintient les conditions d'énergie dans toute région intérieure fixée à l'avance. Voir la [comparaison en français](output/pdf/comparison-fr.pdf) et les sections 5 et 6 de l'article.

Le [module de comparaison](ConformalComparison.lean) dérive deux profils conformes et évalue les formules réduites. La réduction depuis le tenseur d'Einstein de ces métriques est vérifiée séparément en [quatre dimensions](check_geometry.py) et dans la [géométrie des sphères](check_comparison.py). Pour la couronne, le calcul du tenseur depuis la métrique est formalisé en Lean.

## Reproduction

Utiliser Lean et Mathlib 4.24.0, avec [Elan](https://lean-lang.org/install/) et [uv](https://docs.astral.sh/uv/). Les versions Lean et les révisions des dépendances sont fixées dans le dépôt. Depuis la racine, télécharger les modules nécessaires puis exécuter les contrôles.

```sh
lake exe cache get Mathlib.Analysis.BoundedVariation Mathlib.Analysis.Calculus.ContDiff.Operations Mathlib.Analysis.Calculus.Deriv.Add Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Analysis.Calculus.Deriv.Inverse Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.SpecialFunctions.SmoothTransition Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.MeasureTheory.Function.AbsolutelyContinuous Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.FunProp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Algebra.Order.Field
./verify.sh
```

Si le compilateur local est dépourvu des bibliothèques statiques nécessaires à la liaison de l’exécutable de cache, après récupération des dépendances, on peut remplacer `lake exe cache get` par `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get` avec la même liste de modules. Sans uv, utiliser Python 3.10 ou plus récent avec SymPy 1.14.0 installé.

La commande `./verify.sh` traite les avertissements comme des erreurs. Elle exécute [78 contrôles d’axiomes](Audit.lean) et [3 contrôles complémentaires](RelecturePeng.lean), puis 87 contrôles symboliques. Les seuls axiomes autorisés sont `propext`, `Classical.choice` et `Quot.sound`. Les deux théorèmes principaux ne dépendent d'aucune des treize déclarations de l'ancien profil testées dans l'audit.

Les trois PDF et leurs figures vectorielles se reconstruisent avec Tectonic et ReportLab via `uv run --script paper/render.py`.

## Statut au 12 décembre 2026

L’auteur a guidé le travail et vérifié les résultats avec Lean. OpenAI Codex et GPT-6.3 Astra ont contribué à la construction, au raisonnement, à la recherche bibliographique, au code, à la rédaction et aux relectures. Une version antérieure a fait l’objet d’une relecture humaine informelle. Ce travail n’a pas fait l’objet d’une évaluation scientifique par les pairs. Aucune priorité n’est revendiquée.

La [licence MIT](LICENSE-CODE) s'applique aux sources Lean et aux scripts. Le texte et les PDF du manuscrit et des notes sont exclus de ce périmètre.
